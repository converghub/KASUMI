import ImpactPopulationSampler
import ImpactPopulationSum

/-! Finite population on every compact observation window. Finiteness uses bounded local mass flux, not a global bound on strengths. -/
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

theorem population_finite (ht : traceable C p) (hp : Window φ) :
    IsFiniteMeasure (population C p φ) := by
  induction p generalizing φ with
  | leaf => rw [population]; infer_instance
  | split g l r hl hr =>
    haveI := hl ht.1 (restrict_window hp g (-1))
    haveI := hr ht.2.1 (restrict_window hp g 1)
    haveI : IsFiniteMeasure (captured C g l r φ) :=
      finite_sum (fun i => finite (carriers ht hp i).1 _)
    rw [population]
    infer_instance

def total (C : Face I → I → Site) (H : Plane → ℝ) (e : Face I) :=
  ∑ i, debit (C e i) H

theorem section_eq {g : Graph} {l r : Mesh I}
    (ht : traceable C (.split g l r)) (hp : Window φ)
    (hi : Integrable (positive.indicator H) (captured C g l r φ)) :
    Integrable (fun y => total C H (meet g l r y) * φ (face g y)) ∧
    area g (total C H ∘ meet g l r) φ = ∫ q, positive.indicator H q ∂captured C g l r φ := by
  have u := transport_sum (d := carrierMass C g l r φ) (m := corner C g l r)
    (fun i => (carriers ht hp i).2.1) (fun i => (carriers ht hp i).2.2.1)
    (fun i => (carriers ht hp i).2.2.2) hi
  have he : (fun y => total C H (meet g l r y) * φ (face g y)) =
      fun y => ∑ i, carrierMass C g l r φ i y * positive.indicator H (corner C g l r i y) := by
    funext y
    rw [total,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp only [area,Function.comp_apply]
  rw [he]
  exact u

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.population_finite
#print axioms Kasumi.Impact.Atlas.Calorimetry.section_eq
