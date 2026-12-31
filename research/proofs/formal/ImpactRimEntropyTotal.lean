import ImpactRimEntropySum

/-! The mixture inequality has its own sharp criterion. Requiring the
inequality separately in both streams is sufficient but can be stricter. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) {φ : Scalar}

theorem mixture_reading (hp : Test φ) (hs : tsupport φ ⊆ domain r c) :
    (∫ z, Wedge.work φ (mixtureFlux r f c) z) =
    (∫ z, Wedge.work φ (entropyFlux r f c false) z) +
      (∫ z, Wedge.work φ (entropyFlux r f c true) z) := by
  have he : Wedge.work φ (mixtureFlux r f c) = Wedge.work φ (entropyFlux r f c false) +
      Wedge.work φ (entropyFlux r f c true) := by
    funext z
    simp only [Wedge.work,mixtureFlux,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  rw [he]
  exact integral_add (entropy_integrable r f c false hp hs) (entropy_integrable r f c true hp hs)

theorem mixture_of_streams (h : SecondLaw r f c) : MixtureLaw r f c := by
  intro ψ hp hn hs
  rw [mixture_reading r f c hp hs]
  exact add_nonpos (h false ψ hp hn hs) (h true ψ hp hn hs)

theorem mixture_law (hc : mixtureCriticalSlip r ≤ r.d.V) : MixtureLaw r f c := by
  intro ψ hp hn hs
  have hs' := (subset_tsupport ψ).trans hs
  have he := (global_weak (sum_smooth r f c)).equation ψ hp
  rw [sum_work r f c hs,decompose (density_nice (sum_smooth r f c)) _
    (nice hp.smooth.continuous) hp.cpt] at he
  have hv : 0 ≤ Flow.component (mesh r f c) (density (continuedSum r c)) ψ := by
    apply Flow.component_nonneg hs' hn
    refine Eventually.of_forall fun z hz => ?_
    change 0 ≤ bulk (mesh r f c) (density (continuedSum r c)) z
    rw [sum_density r f c z hz]
    exact add_nonneg (entropy_bulk r f c false z hz).1 (entropy_bulk r f c true z hz).1
  have hj : 0 ≤ surface (mesh r f c) (jump (continuedSum r c)) ψ := by
    apply surface_pos _ hs' hn
    exact edges_local (sum_edges r f c hc) Subset.rfl
      (fun e hz h => h.trans_eq (sum_jump r c e hz.1.2.2.le).symm)
  exact (le_add_of_nonneg_right (add_nonneg hv hj)).trans_eq he

theorem mixture_violation (hc : r.d.V < mixtureCriticalSlip r) {T : ℝ} (hT : 0 < T) :
    ∃ ψ, Test ψ ∧ 0 ≤ ψ ∧ tsupport ψ ⊆ wakeWindow r c T ∧
      0 < ∫ z, Wedge.work ψ (mixtureFlux r f c) z := by
  refine wake_violation r f c (sum_smooth r f c) (fun _ hs => sum_work r f c hs) ?_ hT
  filter_upwards [mixture_below r hc] with t ht
  intro v hv
  rw [sum_jump _ _ _ (show point (slipFace r true v) 2 ≤ 2 from
    (Rail.plane_height v 1).trans_le one_lt_two.le),sum_slip]
  exact ht _ hv (Rail.plane_height _ _)

theorem mixture_law_iff : MixtureLaw r f c ↔ mixtureCriticalSlip r ≤ r.d.V := by
  refine ⟨fun h => ?_,mixture_law r f c⟩
  by_contra! hc
  obtain ⟨ψ,hp,hn,hs,he⟩ := mixture_violation r f c hc one_pos
  exact not_lt.mpr (h ψ hp hn (hs.trans (inter_subset_left.trans inter_subset_left))) he

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.mixture_reading
#print axioms Kasumi.Impact.Atlas.Rim.mixture_of_streams
#print axioms Kasumi.Impact.Atlas.Rim.mixture_law
#print axioms Kasumi.Impact.Atlas.Rim.mixture_violation
#print axioms Kasumi.Impact.Atlas.Rim.mixture_law_iff
