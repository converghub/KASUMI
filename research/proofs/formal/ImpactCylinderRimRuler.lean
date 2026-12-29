import ImpactCylinderRimOptimalBook

/-! Matched chamber rulers. A cubic change of the height coordinate
compensates for the quadratic heat densities on both sliding layers.
The two normalized second moments then have exactly the same gain. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def accumulated (x : ℝ) := ∫ t in (0:ℝ)..x, rise t
def lowerMask (w y : ℝ) := rise (w*(1-y^3))
def upperMask (w y : ℝ) := rise (w/7*(y^3-1))
def attenuation (w : ℝ) := (w-1/2)/w

theorem accumulated_deriv (x : ℝ) : HasDerivAt accumulated (rise x) x :=
  intervalIntegral.integral_hasDerivAt_right (rise_smooth.continuous.intervalIntegrable _ _)
    (rise_smooth.continuous.stronglyMeasurableAtFilter _ _) rise_smooth.continuous.continuousAt

theorem accumulated_one : accumulated 1 = 1/2 := by
  have he : EqOn rise cubic (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ h => rise_core h
  have h₂ : Continuous (fun y : ℝ => 3*y^2) := by fun_prop
  have h₃ : Continuous (fun y : ℝ => 2*y^3) := by fun_prop
  rw [accumulated,intervalIntegral.integral_congr he]
  unfold cubic
  rw [intervalIntegral.integral_sub (h₂.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    polynomial_integral,polynomial_integral]
  norm_num

theorem accumulated_tail {w : ℝ} (hw : 1 ≤ w) : accumulated w = w-1/2 := by
  have he : EqOn rise (fun _ => 1) (uIcc 1 w) := by
    rw [uIcc_of_le hw]
    exact fun _ h => rise_after h.1
  have hh : (∫ t in (0:ℝ)..1, rise t) = 1/2 := accumulated_one
  rw [accumulated,← intervalIntegral.integral_add_adjacent_intervals
    (rise_smooth.continuous.intervalIntegrable 0 1)
    (rise_smooth.continuous.intervalIntegrable 1 w),hh,intervalIntegral.integral_congr he]
  simp
  ring

theorem lower_smooth (w : ℝ) : ContDiff ℝ 1 (lowerMask w) :=
  rise_smooth.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 3)))

theorem upper_smooth (w : ℝ) : ContDiff ℝ 1 (upperMask w) :=
  rise_smooth.comp (contDiff_const.mul ((contDiff_id.pow 3).sub contDiff_const))

theorem lower_off {w y : ℝ} (hw : 1 ≤ w) (hy : 1 ≤ y) : lowerMask w y = 0 :=
  rise_before (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hw)
    (sub_nonpos.mpr (one_le_pow₀ hy)))

theorem upper_off {w y : ℝ} (hw : 1 ≤ w) (hy : y ≤ 1) : upperMask w y = 0 := by
  have hh : y^3 ≤ 1 := by
    rcases le_total y 0 with h|h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) h]
    exact pow_le_one₀ h hy
  exact rise_before (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (zero_le_one.trans hw)
    (by norm_num)) (sub_nonpos.mpr hh))

theorem attenuation_bounds {w : ℝ} (hw : 1 ≤ w) :
    0 < attenuation w ∧ attenuation w ≤ 1 ∧ (w-1)/attenuation w < w := by
  have hp : 0 < w := zero_lt_one.trans_le hw
  have ha : 0 < attenuation w := div_pos (by linarith) hp
  refine ⟨ha,(div_le_one hp).mpr (by linarith),(div_lt_iff₀ ha).mpr ?_⟩
  rw [attenuation,mul_div_cancel₀ _ hp.ne']
  linarith

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.accumulated_deriv
#print axioms Kasumi.Impact.Atlas.Cylinder.accumulated_one
#print axioms Kasumi.Impact.Atlas.Cylinder.accumulated_tail
#print axioms Kasumi.Impact.Atlas.Cylinder.lower_smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.upper_smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.lower_off
#print axioms Kasumi.Impact.Atlas.Cylinder.upper_off
#print axioms Kasumi.Impact.Atlas.Cylinder.attenuation_bounds
