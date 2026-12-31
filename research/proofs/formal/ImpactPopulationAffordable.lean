import ImpactPopulationTree
import ImpactPopulationBracket

/-! Exact physical finiteness, with no global bounds on state space or on either material energy separately. -/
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

/-- Each exposed sheet has a finite measured load on the clipped window. -/
def charged (U : Face I → ℝ) : Mesh I → Scalar → Prop
  | .leaf _, _ => True
  | .split g l r, φ =>
    charged U l ((side g (-1)).indicator φ) ∧ charged U r ((side g 1).indicator φ) ∧
      Integrable (fun y => U (meet g l r y) * φ (face g y))

variable {U : Face I → ℝ}

omit [Fintype I] in
theorem paid (hu : RegularFaces U p) (hp : Window φ) : charged U p φ := by
  induction p generalizing φ with
  | leaf => trivial
  | split g l r hl hr =>
    rw [RegularFaces] at hu
    exact ⟨hl hu.1 (restrict_window hp g (-1)),hr hu.2.1 (restrict_window hp g 1),
      area_able g hu.2.2 hp.nice hp.finite⟩

theorem affordable (hu : charged U p φ) (ht : traceable C p) (hp : Window φ)
    (hi : Integrable (positive.indicator H) (population C p φ)) (a : ℝ) :
    charged (fun e => U e + a * total C H e) p φ := by
  induction p generalizing φ with
  | leaf => trivial
  | split g l r hl hr =>
    rw [population] at hi
    obtain ⟨hlr,hf⟩ := integrable_add_measure.mp hi
    obtain ⟨hil,hir⟩ := integrable_add_measure.mp hlr
    refine ⟨hl hu.1 ht.1 (restrict_window hp g (-1)) hil,
      hr hu.2.1 ht.2.1 (restrict_window hp g 1) hir,?_⟩
    simpa only [Pi.add_def,add_mul,mul_assoc] using
      hu.2.2.add ((section_eq ht hp hf).1.const_mul a)

theorem purchase {d : Vec → ℝ} {m : Vec → Plane}
    (hd : Measurable d) (hp : ∀ y, 0 ≤ d y) (hm : Measurable m) (h : Measurable H)
    (hi : Integrable (fun y => d y * H (m y))) : Integrable H (transport d m) := by
  apply (integrable_map_measure h.aestronglyMeasurable hm.aemeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul
    (f := fun y => (d y).toNNReal) hd.real_toNNReal).mpr
  simpa only [NNReal.smul_def,Real.coe_toNNReal _ (hp _),smul_eq_mul,Function.comp_apply] using hi

theorem measurable_debit (hf : Envelope.Stable F) (S : Set Plane) :
    Measurable (positive.indicator (ceiling S F - F)) := by
  have hm : Measurable (positive.indicator F) := by
    classical
    exact (continuous_law hf).measurable_piecewise (continuousOn_const) positive_open.measurableSet
  rw [indicator_sub']
  exact ((ceiling_measurable hf S).indicator positive_open.measurableSet).sub hm

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.paid
#print axioms Kasumi.Impact.Atlas.Calorimetry.affordable
#print axioms Kasumi.Impact.Atlas.Calorimetry.purchase
#print axioms Kasumi.Impact.Atlas.Calorimetry.measurable_debit
