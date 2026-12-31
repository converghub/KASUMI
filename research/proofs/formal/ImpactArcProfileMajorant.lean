import ImpactArcProfileSeries

/-! The geometric majorant bounds any series with coefficients in [0,1].
The monomial origin gives a sign-safe logarithm at all evaluation points. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable {c : ℕ → ℝ} {v : ℝ}

theorem value_factor (hc : UnitCoeffs c) (hv : v ∈ ball) :
    value c v = (∑' n, c n * v^n)*v := by
  rw [value,←(weights hc hv).tsum_mul_right]
  simp only [pow_succ,mul_assoc]

theorem value_lt (hc : UnitCoeffs c) (hv : v ∈ ball) :
    |value c v| < 1 := by
  have hl : |v| < 1 := by simpa [Real.norm_eq_abs] using radius hv
  have ht := (weights hc hv).norm
  have hh : (∑' n, ‖c n * v^n‖) ≤ ∑' n : ℕ, |v|^n := by
    refine Summable.tsum_le_tsum (fun n => ?_) ht
      (summable_geometric_of_lt_one (abs_nonneg v) hl)
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (hc n).1]
    exact mul_le_of_le_one_left (by positivity) (hc n).2
  have he := (norm_tsum_le_tsum_norm ht).trans hh
  rw [Real.norm_eq_abs,tsum_geometric_of_lt_one (abs_nonneg v) hl] at he
  rw [value_factor hc hv,abs_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  rw [←div_eq_inv_mul,div_lt_one (sub_pos.mpr hl)]
  linarith [abs_bound hv]

theorem one_sub_value_pos (hc : UnitCoeffs c) (hv : v ∈ ball) : 0 < 1-value c v :=
  sub_pos.mpr ((le_abs_self _).trans_lt (value_lt hc hv))

theorem unit_ne (hv : v ∈ ball) : 0 < 1-v :=
  sub_pos.mpr (hv.2.trans (by norm_num))

theorem constant {g : ℝ → ℝ} (hv : v ∈ ball)
    (hg : ∀ y ∈ ball, HasDerivAt g 0 y) : g v = g 0 :=
  (show IsOpen ball from isOpen_Ioo).is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hg y hy).deriv) hv zero_mem

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.value_factor
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.value_lt
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.one_sub_value_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.unit_ne
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.constant
