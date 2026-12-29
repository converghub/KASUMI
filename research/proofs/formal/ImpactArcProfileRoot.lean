import ImpactArcProfileMajorant
import ImpactArcProfileCoefficients

/-! Derive the square-root series from its exact differential equation. The
invariant is the square of the remaining height divided by the radicand. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable {v : ℝ} (hv : v ∈ ball)
include hv

theorem h_equation : 2 * (1-v) * ds h v = 1-value h v := by
  have hd := slopes h_bounds hv
  have hw := values h_bounds hv
  have hm : ds h v = 1/2 + (ds h v * v - (1/2) * value h v) := by
    conv_lhs => rw [ds,hd.tsum_eq_zero_add]
    rw [ds,value,←hd.tsum_mul_right,←hw.tsum_mul_left,
      ←(hd.mul_right v).tsum_sub (hw.mul_left _)]
    have hx : dc h 0 * v^0 = 1/2 := by norm_num [dc,h_zero]
    rw [hx]
    congr 1
    apply tsum_congr
    intro n
    rw [h_step,pow_succ]
    ring
  linarith only [hm]

theorem h_constant :
    HasDerivAt (fun t => (1-value h t)^2/(1-t)) 0 v := by
  have ha := (differential h_bounds hv).const_sub 1
  have hb := (hasDerivAt_id' v).const_sub 1
  refine ((ha.pow 2).div hb (unit_ne hv).ne').congr_deriv ?_
  rw [div_eq_zero_iff]
  left
  norm_num
  linear_combination (value h v - 1) * h_equation hv

theorem root_series : value h v = root v := by
  have he := constant hv (g := fun t => (1-value h t)^2/(1-t))
    (fun _ ht => h_constant ht)
  dsimp only at he
  rw [value_zero] at he
  norm_num at he
  have ht := (div_eq_one_iff_eq (unit_ne hv).ne').mp he
  unfold root
  rw [←ht,Real.sqrt_sq (one_sub_value_pos h_bounds hv).le,sub_sub_cancel]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.h_equation
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.h_constant
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.root_series
