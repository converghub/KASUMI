import ImpactArcProfileSlice
import ImpactArcProfileNormalize

/-! Both transverse corrections are normalized averages over a fixed interval.
The logarithmic correction enters linearly even when the curl changes sign. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (R : ℝ)


def mean (g : ℝ → ℝ) := ∫ u in -(1/2)..1/2, g (u^2)

def lowerArea := R*(1+R*mean root)
def lowerWeight := lowerArea R + R * factor p *
  (Real.log (den p (left R)) - Real.log (base p R) + mean (kernel (alpha p R) (beta p R)))

theorem unit_half {u : ℝ} (hu : u ∈ uIcc (-(1/2)) (1/2)) : |u| ≤ 1/2 := by
  rw [uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at hu
  exact abs_le.mpr hu

theorem root_cont : Continuous root :=
  continuous_const.sub ((continuous_const.sub continuous_id).sqrt)

theorem loss_cont (a b : ℝ) : Continuous (loss a b) :=
  (continuous_const.mul continuous_id).add (continuous_const.mul root_cont)

variable {R} (hR : 0 < R)
include hR

theorem kernel_able : IntervalIntegrable
    (fun u => kernel (alpha p R) (beta p R) (u^2)) volume (-(1/2)) (1/2) := by
  have ha := loss_cont (alpha p R) (beta p R)
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.neg
  apply ((continuous_const.sub (ha.comp (continuous_id.pow 2))).continuousOn.log)
  intro u hu
  exact (pos_of_mul_pos_right ((den_pos p _).trans_eq
    (split_den p hR (unit_half hu))) (base_pos p R).le).ne'

theorem rescale (f : ℝ → ℝ) :
    (∫ z in -(R/2)..R/2, f z) = R * ∫ u in -(1/2)..1/2, f (u*R) := by
  rw [intervalIntegral.integral_comp_mul_right f hR.ne',smul_eq_mul,
    mul_inv_cancel_left₀ hR.ne',show -(1/2:ℝ)*R = -(R/2) by ring,
    show (1/2:ℝ)*R = R/2 by ring]

theorem height_average :
    (∫ u in -(1/2)..1/2, Cylinder.height R (u*R) - lowerY R) = 1+R*mean root := by
  have hi : IntervalIntegrable (fun u : ℝ => root (u^2)) volume (-(1/2)) (1/2) :=
    (root_cont.comp (continuous_id.pow 2)).intervalIntegrable _ _
  calc
    _ = ∫ u in -(1/2)..1/2, 1 + R * root (u^2) := by
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp only
      rw [height_unit hR (unit_half hu),root,lowerY]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
        intervalIntegral.integral_const,intervalIntegral.integral_const_mul,mean,smul_eq_mul]
      ring

theorem lower_area :
    reading (lower R) (fun _ => 1) = lowerArea R := by
  rw [arc_slice hR continuous_const,rescale hR,lowerArea,←height_average hR]
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.unit_half
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.root_cont
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.loss_cont
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.kernel_able
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.rescale
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.height_average
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.lower_area
