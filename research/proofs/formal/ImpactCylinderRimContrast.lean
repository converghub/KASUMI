import ImpactCylinderRimCuts

/-! Exact absolute mass of the signed density left after a drag change
is masked by changes of shear. The cut is a median for y² dy. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def cutWeight (d y : ℝ) := 1/2 - y^2/(2*d^2)

theorem weight_cont (d : ℝ) : Continuous (cutWeight d) := by
  unfold cutWeight
  fun_prop

theorem weight_integral (d u w : ℝ) :
    (∫ y in u..w, cutWeight d y) = (w-u)/2 - (w^3-u^3)/(6*d^2) := by
  have hc : Continuous fun y : ℝ => y^2/(2*d^2) := by fun_prop
  rw [show cutWeight d = (fun y => 1/2-y^2/(2*d^2)) from rfl,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),intervalIntegral.integral_div,intervalIntegral.integral_div,
    polynomial_integral]
  norm_num
  ring

theorem weight_variation {d u w : ℝ} (hu : 0 ≤ u) (hd : d ∈ Ioo u w)
    (he : 2*d^3 = u^3+w^3) :
    (∫ y in u..w, |cutWeight d y|) = d-(u+w)/2 := by
  have hp := hu.trans_lt hd.1
  have hl : EqOn (fun y => |cutWeight d y|) (cutWeight d) (uIcc u d) := by
    rw [uIcc_of_le hd.1.le]
    intro y hy
    apply abs_of_nonneg
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity : 0 < 2*d^2)]
    linarith [pow_le_pow_left₀ (hu.trans hy.1) hy.2 2]
  have hr : EqOn (fun y => |cutWeight d y|) (fun y => -cutWeight d y) (uIcc d w) := by
    rw [uIcc_of_le hd.2.le]
    intro y hy
    apply abs_of_nonpos
    apply sub_nonpos.mpr
    rw [le_div_iff₀ (by positivity : 0 < 2*d^2)]
    linarith [pow_le_pow_left₀ hp.le hy.1 2]
  have hc := (weight_cont d).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable u d) (hc.intervalIntegrable d w),
    intervalIntegral.integral_congr hl,intervalIntegral.integral_congr hr,
    intervalIntegral.integral_neg,weight_integral,weight_integral]
  have hh : d^3-u^3 = w^3-d^3 := by linarith
  rw [hh]
  ring

theorem masked_weight (g : Lens) (d u w k : ℝ) :
    (∫ y in u..w, (g.span y-k) * cutWeight d y) =
      (∫ y in u..w, g.span y)/2 - (∫ y in u..w, g.span y*y^2)/(2*d^2) -
        k*((w-u)/2 - (w^3-u^3)/(6*d^2)) := by
  have he (y : ℝ) : (g.span y-k)*cutWeight d y =
      g.span y/2 - (g.span y*y^2)/(2*d^2) - k*cutWeight d y := by unfold cutWeight; ring
  have h₀ : Continuous fun y => g.span y / 2 := g.smooth.continuous.div_const _
  have h₁ : Continuous fun y => (g.span y*y^2)/(2*d^2) :=
    (g.smooth.continuous.mul (continuous_id.pow _)).div_const _
  have h₂ : Continuous fun y => k*cutWeight d y := continuous_const.mul (weight_cont d)
  simp only [he]
  rw [intervalIntegral.integral_sub ((h₀.sub h₁).intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _),intervalIntegral.integral_sub (h₀.intervalIntegrable _ _)
    (h₁.intervalIntegrable _ _),intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,weight_integral]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.weight_cont
#print axioms Kasumi.Impact.Atlas.Cylinder.weight_integral
#print axioms Kasumi.Impact.Atlas.Cylinder.weight_variation
#print axioms Kasumi.Impact.Atlas.Cylinder.masked_weight
