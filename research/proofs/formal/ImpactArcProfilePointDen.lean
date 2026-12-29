import ImpactArcProfilePoint

/-! Uniform positivity of the actual lower endpoint after rounding K². The
quadratic test is global, so large endpoint coordinates cause no sign loss. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (R : ℝ) {N : ℝ} (hN : 1 < N) (b : ℕ)

theorem point_left (N : ℝ) : (pointRun p R N b).left = exactBand (left R) := rfl

include hN

theorem point_den (x : ℝ) : ((pointRun p R N b).den (exactBand x)).lo = 1+(pointRun p R N b).k2.lo*x^2 := by
  change 1 + (bandMul exactOutward (pointRun p R N b).k2 (bandSq exactOutward (exactBand x))).lo = _
  rw [atom_sq,atom_right _ (square_order p R hN b) (sq_nonneg _)]

theorem den_positive (x : ℝ) : 0 < ((pointRun p R N b).den (exactBand x)).lo := by
  rw [point_den p R hN b]
  have hh := k2_positive p R hN b
  positivity

theorem point_num (x : ℝ) :
    ((pointRun p R N b).num (exactBand x)).lo = 1+(pointRun p R N b).k2.lo*x^2-p.s*x := by
  change ((pointRun p R N b).den (exactBand x)).lo -
    (bandMul exactOutward (pointRun p R N b).slope (exactBand x)).hi = _
  rw [point_den p R hN b,point_slope p R hN b,atom_mul]
  rfl

theorem num_positive (x : ℝ) : 0 < ((pointRun p R N b).num (exactBand x)).lo := by
  rw [point_num p R hN b]
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*(pointRun p R N b).k2.lo by
    have := k2_positive p R hN b
    positivity)
  nlinarith only [sq_nonneg (2*(pointRun p R N b).k2.lo*x-p.s),discriminant_rounded p R hN b]

theorem base_order : (pointRun p R N b).base.lo ≤ (pointRun p R N b).base.hi := by
  have hh : Holds (pointRun p R N b).base (base p R) :=
    plus_band exactOutward (point_band 1)
      (mul_band exactOutward (square_valid p R hN b)
        (square_band exactOutward (point_band (R+1/2))))
  exact hh.1.trans hh.2

theorem point_parameter {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (bandDiv exactOutward (bandMul exactOutward (pointRun p R N b).k2 (exactBand x)) (pointRun p R N b).base).lo := by
  have hh := mul_band exactOutward (square_valid p R hN b) (point_band x)
  apply nonnegative_ratio (hh.1.trans hh.2) (base_order p R hN b) _
    (den_positive p R hN b (R+1/2))
  rw [atom_right _ (square_order p R hN b) hx]
  exact mul_nonneg (k2_positive p R hN b).le hx

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_left
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_den
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.den_positive
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_num
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.num_positive
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.base_order
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_parameter
