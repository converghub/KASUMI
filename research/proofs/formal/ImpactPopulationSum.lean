import ImpactPopulationTransport

/-! Finite populations can mix species without assuming they occupy disjoint sets in the thermodynamic plane. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {M : I → Measure Plane}
variable {H : Plane → ℝ} {d : I → Vec → ℝ} {m : I → Vec → Plane}

theorem part_integral (hi : Integrable H (∑ i, M i)) (i : I) :
    Integrable H (M i) := by
  apply hi.mono_measure
  intro S
  rw [Measure.finset_sum_apply]
  exact Finset.single_le_sum (f := fun j => M j S) (fun _ _ => zero_le _) (Finset.mem_univ i)

theorem finite_sum (h : ∀ i, IsFiniteMeasure (M i)) : IsFiniteMeasure (∑ i, M i) := by
  constructor
  rw [Measure.finset_sum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ => (h i).measure_univ_lt_top

theorem transport_sum (hd : ∀ i, Measurable (d i)) (hp : ∀ i y, 0 ≤ d i y)
    (hm : ∀ i, Measurable (m i)) (h : Integrable H (∑ i, transport (d i) (m i))) :
    Integrable (fun y => ∑ i, d i y * H (m i y)) ∧
      (∫ y, ∑ i, d i y * H (m i y)) = ∫ q, H q ∂∑ i, transport (d i) (m i) := by
  have ht (i) := transport_eq (hd i) (hp i) (hm i) (part_integral h i)
  have hi (i) (_ : i ∈ Finset.univ) := (ht i).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi,integral_finset_sum_measure (fun i _ => part_integral h i)]
  exact Finset.sum_congr rfl fun i _ => (ht i).2

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.part_integral
#print axioms Kasumi.Impact.Atlas.Calorimetry.finite_sum
#print axioms Kasumi.Impact.Atlas.Calorimetry.transport_sum
