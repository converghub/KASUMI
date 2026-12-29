import ImpactCylinderRimRuler

/-! Second moments by a chain rule and endpoint evaluation. The zeroth
moments are fixed geometry constants, used only with calibrated drag. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def leftDrag (w : ℝ) := (∫ y in (0:ℝ)..1, lowerMask w y) / 2
def rightDrag (w : ℝ) := (∫ y in (1:ℝ)..2, upperMask w y) / 2

variable {w : ℝ}

theorem accumulated_zero : accumulated 0 = 0 := by simp [accumulated]

theorem left_moment (hw : 1 ≤ w) :
    (∫ y in (0:ℝ)..1, lowerMask w y * y^2) = attenuation w / 3 := by
  let f (y : ℝ) := accumulated (w*(1-y^3)) / (-3*w)
  have hp := zero_lt_one.trans_le hw
  have hd (y : ℝ) : HasDerivAt f (lowerMask w y*y^2) y := by
    have ha := (((hasDerivAt_id' y).pow 3).const_sub 1).const_mul w
    apply (((accumulated_deriv _).comp y ha).div_const (-3*w)).congr_deriv
    simp [lowerMask]
    field_simp
    ring
  have hc : Continuous fun y => lowerMask w y * y^2 :=
    (lower_smooth w).continuous.mul (continuous_id.pow _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hc.intervalIntegrable _ _)]
  simp [f,accumulated_zero,accumulated_tail hw,attenuation]
  ring

theorem right_moment (hw : 1 ≤ w) :
    (∫ y in (1:ℝ)..2, upperMask w y * y^2) = attenuation w * (7/3) := by
  let f (y : ℝ) := accumulated (w/7*(y^3-1)) / (3*w/7)
  have hp := zero_lt_one.trans_le hw
  have hd (y : ℝ) : HasDerivAt f (upperMask w y*y^2) y := by
    have ha := (((hasDerivAt_id' y).pow 3).sub_const 1).const_mul (w/7)
    apply (((accumulated_deriv _).comp y ha).div_const (3*w/7)).congr_deriv
    simp [upperMask]
    field_simp
    ring
  have hc : Continuous fun y => upperMask w y * y^2 :=
    (upper_smooth w).continuous.mul (continuous_id.pow _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hc.intervalIntegrable _ _)]
  simp [f,show w/7*(2^3-1) = w by ring,accumulated_zero,accumulated_tail hw,attenuation]
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.accumulated_zero
#print axioms Kasumi.Impact.Atlas.Cylinder.left_moment
#print axioms Kasumi.Impact.Atlas.Cylinder.right_moment
