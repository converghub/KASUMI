import ImpactPopulationSection

/-! No double counting at nested surfaces. The spliced source and the recursively clipped population implement the same functional. -/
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

variable {U : Face I → ℝ}

theorem surface_eq (hu : RegularFaces U p) (ht : traceable C p) (hp : Window φ)
    (hi : Integrable (positive.indicator H) (population C p φ)) (a : ℝ) :
    surface p (fun e => U e + a*total C H e) φ =
      surface p U φ + a * ∫ q, positive.indicator H q ∂population C p φ := by
  induction p generalizing φ with
  | leaf => simp [population,surface_leaf]
  | split g l r hl hr =>
    rw [RegularFaces] at hu
    rw [population] at hi ⊢
    obtain ⟨hlr,hf⟩ := integrable_add_measure.mp hi
    obtain ⟨hil,hir⟩ := integrable_add_measure.mp hlr
    have hv := section_eq ht hp hf
    have he : area g ((fun e => U e + a*total C H e) ∘ meet g l r) φ =
        area g (U ∘ meet g l r) φ + a*(∫ q, positive.indicator H q ∂captured C g l r φ) := by
      rw [←hv.2]
      simp only [area,Function.comp_apply,add_mul,mul_assoc]
      erw [integral_add (area_able g hu.2.2 hp.nice hp.finite) (hv.1.const_mul a)]
      rw [integral_const_mul]
      rfl
    rw [surface_split,surface_split,integral_add_measure hlr hf,integral_add_measure hil hir,he,
      hl hu.1 ht.1 (restrict_window hp g (-1)) hil,
      hr hu.2.1 ht.2.1 (restrict_window hp g 1) hir]
    ring

theorem sample_eq (hu : RegularFaces U p) (ht : traceable C p) (hp : Window φ)
    (hi : IntegrableOn H positive (population C p φ)) (a : ℝ) :
    surface p (fun e => U e + a*total C H e) φ =
      surface p U φ + a * ∫ q in positive, H q ∂population C p φ := by
  rw [surface_eq hu ht hp (hi.integrable_indicator positive_open.measurableSet),
    integral_indicator positive_open.measurableSet]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.surface_eq
#print axioms Kasumi.Impact.Atlas.Calorimetry.sample_eq
