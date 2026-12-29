import ImpactMeasureObservability

/-! A row of the sensor matrix is a measure. A linear combination is identified by matching its positive and negative populations. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

open MeasureTheory

variable {E ι : Type*} [MeasurableSpace E] [Fintype ι]
variable (M : ι → Measure E) (w : ι → ℝ)

def halfPopulation : Measure E := ∑ i, ENNReal.ofReal (w i) • M i

theorem finite_population [∀ i, IsFiniteMeasure (M i)] : IsFiniteMeasure (halfPopulation M w) := by
  constructor
  rw [halfPopulation,Measure.finset_sum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ => by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def moment (g : E → ℝ) (i : ι) := ∫ x, g x ∂M i

theorem weighted_integral {g : E → ℝ} (hg : ∀ i, Integrable g (M i)) :
    (∫ x, g x ∂halfPopulation M w) = ∑ i, max (w i) 0 * moment M g i := by
  rw [halfPopulation,integral_finset_sum_measure
    (fun i _ => (hg i).smul_measure (ENNReal.ofReal_ne_top (r := w i)))]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal',smul_eq_mul,moment]

theorem dot_moment {g : E → ℝ} (hg : ∀ i, Integrable g (M i)) :
    ∑ i, w i * moment M g i =
      (∫ x, g x ∂halfPopulation M w) - (∫ x, g x ∂halfPopulation M (-w)) := by
  rw [weighted_integral M _ hg,weighted_integral M _ hg,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.neg_apply,←sub_mul]
  congr 1
  rcases le_total (w i) 0 with h | h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

def Balanced (U : Set E) : Prop :=
  (halfPopulation M w).restrict U = (halfPopulation M (-w)).restrict U

theorem restriction (U : Set E) :
    halfPopulation (fun i => (M i).restrict U) w = (halfPopulation M w).restrict U := by
  ext C hC
  simp only [halfPopulation,Measure.finset_sum_apply,Measure.smul_apply,Measure.restrict_apply hC]

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.finite_population
#print axioms Kasumi.Impact.Envelope.Observation.weighted_integral
#print axioms Kasumi.Impact.Envelope.Observation.dot_moment
#print axioms Kasumi.Impact.Envelope.Observation.restriction
