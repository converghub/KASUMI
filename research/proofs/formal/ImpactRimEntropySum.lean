import ImpactRimEntropyMixture

/-! Summing the physical currents commutes with weak differentiation
on the observation domain. The sum retains the signed exchange divided
by each stream's own temperature. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (j : Bool) (x : X) (y : Vec)

def mixtureFlux := entropyFlux r f c false + entropyFlux r f c true
def continuedSum (m : Flow.State Bool) := continuedCurrent r c false m + continuedCurrent r c true m
def sumProduction (m : Flow.State Bool) := volumeEntropy false m + volumeEntropy true m
def sumJump (e : Flow.Face Bool) := jump (entropyCurrent r c false) e + jump (entropyCurrent r c true) e

def MixtureLaw : Prop :=
  ∀ φ, Test φ → 0 ≤ φ → tsupport φ ⊆ domain r c →
    (∫ x, Wedge.work φ (mixtureFlux r f c) x) ≤ 0

theorem sum_smooth : Smooth (mesh r f c) (continuedSum r c) := by
  have h : Every (fun m => ∀ i k, ContDiff ℝ 1 (continuedCurrent r c i m k)) (mesh r f c) :=
    Flow.every_all (fun i => entropy_smooth i r f c)
  exact every_mono h fun _ hm k => (hm false k).add (hm true k)

theorem sum_work {φ : Scalar} (hs : tsupport φ ⊆ domain r c) :
    Wedge.work φ (readout (mesh r f c) (continuedSum r c)) =
      Wedge.work φ (mixtureFlux r f c) := by
  have he (C D : Current) : Wedge.work φ (C + D) = Wedge.work φ C + Wedge.work φ D := by
    funext z
    simp only [Wedge.work,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  change Wedge.work φ (readout (mesh r f c) (continuedCurrent r c false) +
    readout (mesh r f c) (continuedCurrent r c true)) = _
  rw [he,continued_work r f c false hs,continued_work r f c true hs,mixtureFlux,he]
  rfl

theorem sum_density (hx : x ∈ domain r c) :
    bulk (mesh r f c) (density (continuedSum r c)) x =
      bulk (mesh r f c) sumProduction x := by
  let m := select (mesh r f c) x
  have h (i : Bool) (k : Slot) : DifferentiableAt ℝ (continuedCurrent r c i m k) x :=
    (every_select (entropy_smooth i r f c) x k).differentiable le_rfl x
  have hs (i : Bool) : density (continuedCurrent r c i) m x = volumeEntropy i m x := by
    rw [continued_density r c i m x hx.1.2.2]
    exact every_select (entropy_density r f c i x hx.1.2.2) x
  change density (continuedSum r c) m x = volumeEntropy false m x + volumeEntropy true m x
  rw [←hs,←hs]
  have he (k : Slot) : dx k (continuedSum r c m k) x =
      dx k (continuedCurrent r c false m k) x + dx k (continuedCurrent r c true m k) x := by
    change dx k (fun z => continuedCurrent r c false m k z + continuedCurrent r c true m k z)
      x = _
    unfold dx
    rw [fderiv_add (h false k) (h true k),ContinuousLinearMap.add_apply]
  simp only [density,divergence,he,Finset.sum_add_distrib]

theorem sum_jump (e : Flow.Face Bool) (hy : point e 2 ≤ 2) :
    jump (continuedSum r c) e = sumJump r c e := by
  rw [sumJump,←continued_jump r c false e hy,←continued_jump r c true e hy]
  simp only [jump,normal,Wedge.work,continuedSum,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  ring

theorem mixture_balance {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ domain r c) :
    (∫ z, Wedge.work φ (mixtureFlux r f c) z) +
      account sumProduction (sumJump r c) (mesh r f c) φ = 0 := by
  rw [←sum_work r f c hs]
  refine assemble (sum_smooth r f c) (A := domain r c)
    ⟨Eventually.of_forall (fun z hz => sum_density r f c z hz),?_⟩ hp ((subset_tsupport φ).trans hs)
  exact edges_local (law r f c).2 Subset.rfl (fun e h _ => sum_jump r c e h.1.2.2.le)

theorem sum_slip : sumJump r c (slipFace r j y) = mixtureSlip r j (face (plane 1) y) := by
  rw [sumJump,slip_entropy,slip_entropy,mixtureSlip]

theorem sum_stack (hc : mixtureCriticalSlip r ≤ r.d.V) {A : Set X} (ha : A ⊆ domain r c) :
    OnEdges (fun e => 0 ≤ sumJump r c e) (stack r f c j) A := by
  refine ⟨⟨trivial,trivial,Eventually.of_forall fun z _ => ?_⟩,
    ⟨trivial,trivial,Eventually.of_forall fun z hz => ?_⟩,Eventually.of_forall fun z _ => ?_⟩
  · exact add_nonneg (arc_entropy r f c false j z).ge (arc_entropy r f c true j z).ge
  · exact (mixture_above r j _ hc (ha hz.1).1.1 (Rail.plane_height _ _)).le.trans_eq
      (sum_slip r c j z).symm
  exact add_nonneg (free_entropy r f c false j z).ge (free_entropy r f c true j z).ge

theorem sum_edges (hc : mixtureCriticalSlip r ≤ r.d.V) :
    OnEdges (fun e => 0 ≤ sumJump r c e) (mesh r f c) (domain r c) :=
  ⟨sum_stack r f c false hc inter_subset_left,sum_stack r f c true hc inter_subset_left,
    Eventually.of_forall fun z hz => add_nonneg (front_entropy r f c false z hz.1.2.2).le
      (front_entropy r f c true z hz.1.2.2).le⟩

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.sum_smooth
#print axioms Kasumi.Impact.Atlas.Rim.sum_work
#print axioms Kasumi.Impact.Atlas.Rim.sum_density
#print axioms Kasumi.Impact.Atlas.Rim.sum_jump
#print axioms Kasumi.Impact.Atlas.Rim.mixture_balance
#print axioms Kasumi.Impact.Atlas.Rim.sum_slip
#print axioms Kasumi.Impact.Atlas.Rim.sum_stack
#print axioms Kasumi.Impact.Atlas.Rim.sum_edges
