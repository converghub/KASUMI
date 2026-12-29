import ImpactArcProfileLogCoeff

/-! The triangular recurrence is the exact Cauchy product giving (1-P) C' = P'.
Absolute convergence is proved from finite coefficient bounds. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable {v : ℝ} (hv : v ∈ ball) {c : ℕ → ℝ} (hc : Budget c)
include hv hc

theorem log_equation :
    ds (logCoeff c) v - ds c v = ds (logCoeff c) v * value c v := by
  have hh := slopes (log_unit c hc) hv
  have hs := slopes (budget_unit hc) hv
  have hw := weights (budget_unit hc) hv
  rw [value_factor (budget_unit hc) hv,←mul_assoc,ds,ds,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hh.norm hw.norm,←tsum_mul_right,
    ←hh.tsum_sub hs,(hh.sub hs).tsum_eq_zero_add]
  have he : dc (logCoeff c) 0 = dc c 0 := by
    rw [recurrence,cross,Finset.range_zero,Finset.sum_empty,add_zero]
  rw [he,sub_self,zero_add]
  apply tsum_congr
  intro n
  rw [←sub_mul,recurrence,add_sub_cancel_left,cross,Nat.add_sub_cancel,
    Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [pow_succ]
  have hp : v^n = v^j * v^(n-j) := by
    rw [←pow_add,Nat.add_sub_of_le hu]
  rw [hp]
  ring

theorem log_derivative :
    HasDerivAt (fun t => -Real.log (1-value c t)) (ds (logCoeff c) v) v := by
  have hp := one_sub_value_pos (budget_unit hc) hv
  have hd := (differential (budget_unit hc) hv).const_sub 1
  refine ((hd.log hp.ne').neg).congr_deriv ?_
  rw [neg_div,neg_neg,div_eq_iff hp.ne']
  linarith only [log_equation hv hc]

theorem log_series : value (logCoeff c) v = -Real.log (1-value c v) := by
  let g := fun t => value (logCoeff c) t - -Real.log (1-value c t)
  have hg : g v = g 0 := by
    apply constant hv
    intro y hy
    exact ((differential (log_unit c hc) hy).sub (log_derivative hy hc)).congr_deriv
      (sub_self _)
  apply sub_eq_zero.mp
  exact hg.trans (by simp [g,value_zero])

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.log_equation
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.log_derivative
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.log_series
