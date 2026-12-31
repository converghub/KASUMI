import ImpactPopulationJump

/-! Changing a common constitutive law inside a general finite graph partition. The bulk solution, all 18 right hand sides and the unchanged joints persist. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {p : Mesh I} {A : Set X}
variable {J : Loads I} {C : Face I → I → Site}
variable {S : Set Plane} {t : ℝ} {F G H : Plane → ℝ}
variable {φ : Scalar}

def debit (m : Site) (H : Plane → ℝ) := |m.mass| * positive.indicator H m.state

def alter (J : Loads I) (C : Face I → I → Site) (H : Plane → ℝ) : Loads I :=
  fun e i => move (J e i) (debit (C e i) H)

def Labelled (S : Set Plane) (hf : Envelope.Stable F)
    (J : Loads I) (C : Face I → I → Site) (p : Mesh I) (A : Set X) :=
  OnEdges (fun e => ∀ i, Reading S hf e.g (point e) (e.l.phase i) (e.r.phase i)
    (J e i) (C e i)) p A

omit [Fintype I] in
theorem invariance (J : Loads I) (C : Face I → I → Site) (H : Plane → ℝ) (i : I) (q : Qty) :
    rhs (alter J C H) i q = rhs J i q := by
  ext e
  exact congrFun (right_eq (debit (C e i) H)) q

variable {hf : Envelope.Stable F}

omit [Fintype I] in
theorem relabel (h : Labelled S hf J C p A) (hg : CompatibleLaw t cone positive S F G) :
    Labelled S (fun x hx => (hg.stable x hx).1) (alter J C (G-F)) C p A := by
  apply edges_mono h
  intro e he i
  have hm := (read_physical (he i)).2
  rw [alter,debit,abs_of_nonneg hm.1,indicator_of_mem hm.2]
  exact replacement hg (he i)

theorem flow (h : Labelled S hf J C p A) (hg : CompatibleLaw t cone positive S F G)
    (hc : CoupledLaw p J A) : CoupledLaw p (alter J C (G-F)) A := by
  refine ⟨hc.1,edges_mono (edges_and hc.2 (relabel h hg)) ?_⟩
  exact fun _ he => ⟨he.1.1,fun i => ⟨(read_physical (he.2 i)).1,(he.1.2 i).2⟩⟩

theorem weak_iff (J : Loads I) (C : Face I → I → Site) (H : Plane → ℝ) :
    Distribution p (alter J C H) A ↔ Distribution p J A := by
  simp only [Distribution,invariance]

theorem weak_flow (h : Labelled S hf J C p A) (hg : CompatibleLaw t cone positive S F G)
    (hc : CoupledLaw p J A) (hs : SmoothFlux p) :
    CoupledLaw p (alter J C (G-F)) A ∧ Distribution p (alter J C (G-F)) A :=
  ⟨flow h hg hc,distributional hs (flow h hg hc)⟩

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.invariance
#print axioms Kasumi.Impact.Atlas.Calorimetry.relabel
#print axioms Kasumi.Impact.Atlas.Calorimetry.flow
#print axioms Kasumi.Impact.Atlas.Calorimetry.weak_iff
#print axioms Kasumi.Impact.Atlas.Calorimetry.weak_flow
