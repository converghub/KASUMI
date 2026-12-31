import ImpactGridBoxPropagation

/-!
Positive output gains have a relative enclosure even near zero time. A frozen run
has zero gain exactly and satisfies the same bound.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

theorem retained_floor (ht : 0 < T) (d : Grid) :
    minimumRate T d ≤ retained (step T d)*implicitBase (step T d) := by
  have he : retained (step T d)*implicitBase (step T d) = 2*minimumRate T d := by
    have h := step_pos ht d
    rw [retained,implicitBase,minimumRate]
    field_simp
    ring
  rw [he]
  linarith only [rate_pos ht d]

theorem implicitLoss_floor (p : ℕ) (ht : 0 < T) (d : Grid) :
    minimumRate T d ≤ (implicitLoss p T d).lo := by
  have hp := step_pos ht d
  refine le_trans (retained_floor ht d) (le_trans ?_ (le_max_left _ _))
  exact mul_le_of_le_one_right (retained_range hp).1.le (implicit_range hp).2.le

theorem stoppedLoss_floor (p : ℕ) (ht : 0 < T) (d : Grid) (hj : 0 < d.j) :
    minimumRate T d ≤ (stoppedLoss p T d).lo := by
  rw [stoppedLoss,if_neg hj.ne']
  exact le_trans (retained_floor ht d) (le_max_left _ _)

variable (r : Operating p T d)
include r

theorem implicit_relative :
    width (implicitLoss p T d) ≤ 1/10^150 * (implicitLoss p T d).lo :=
  (implicitLoss_width p (duration_pos r) d).trans ((iteration_cost r).trans
    ((by decide +kernel : (2:ℚ)/10^186 ≤ 1/10^150*(1/10^25)).trans
      (mul_le_mul_of_nonneg_left
        ((rate_min r).trans (implicitLoss_floor p (duration_pos r) d)) (by norm_num))))

theorem stopped_relative : width (stoppedLoss p T d) ≤ 1/10^150 * (stoppedLoss p T d).lo := by
  by_cases h : d.j = 0
  · simp [stoppedLoss,h,width,point]
  exact (stoppedLoss_width p (duration_pos r) d r.sweeps).trans ((iteration_cost r).trans
    ((by decide +kernel : (2:ℚ)/10^186 ≤ 1/10^150*(1/10^25)).trans
      (mul_le_mul_of_nonneg_left
        ((rate_min r).trans (stoppedLoss_floor p (duration_pos r) d (Nat.pos_of_ne_zero h)))
        (by norm_num))))

theorem exact_relative : width (implicitGain p T d) ≤ 1/10^141 * (implicitGain p T d).lo := by
  have h := duration_pos r
  have hx := quotient_width (implicitLoss_pos p h d).le (released_pos p h)
    (ordered (released_holds p h r.upper)) (by norm_num : (0:ℚ) ≤ 1/10^150)
    (implicit_relative r) (release_relative r)
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ (implicitGain_pos p h r.upper d).le)
  decide +kernel

theorem gain_relative : width (finiteGain p T d) ≤ 1/10^141 * (finiteGain p T d).lo := by
  by_cases hj : d.j = 0
  · rw [frozen_gain _ _ _ hj,point_width]
    simp [point]
  have h := duration_pos r
  have hx := quotient_width (stoppedLoss_nonneg p h d) (released_pos p h)
    (ordered (released_holds p h r.upper)) (by norm_num : (0:ℚ) ≤ 1/10^150)
    (stopped_relative r) (release_relative r)
  refine hx.trans (mul_le_mul_of_nonneg_right ?_
    (finiteGain_pos p h r.upper d (Nat.pos_of_ne_zero hj)).le)
  decide +kernel

theorem exact_absolute : width (implicitGain p T d) ≤ 1/10^141 := by
  refine scaled_width (by norm_num) (exact_relative r) ?_
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_one]
  exact (implicitGain_holds p (duration_pos r) r.upper d).1.trans
    (speed_cut (cast_pos (duration_pos r) d) d.steps).le

theorem gain_absolute : width (finiteGain p T d) ≤ 1/10^141 := by
  refine scaled_width (by norm_num) (gain_relative r) ?_
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_one]
  refine (finiteGain_holds p (duration_pos r) r.upper d).1.trans ?_
  rw [gain_split,exactGain]
  have ht := cast_pos (duration_pos r) d
  linarith only [speed_cut ht d.steps,(damping_bounds ht d.steps d.j).2]

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.retained_floor
#print axioms Kasumi.Impact.Port.GridBox.implicitLoss_floor
#print axioms Kasumi.Impact.Port.GridBox.stoppedLoss_floor
#print axioms Kasumi.Impact.Port.GridBox.implicit_relative
#print axioms Kasumi.Impact.Port.GridBox.stopped_relative
#print axioms Kasumi.Impact.Port.GridBox.exact_relative
#print axioms Kasumi.Impact.Port.GridBox.gain_relative
#print axioms Kasumi.Impact.Port.GridBox.exact_absolute
#print axioms Kasumi.Impact.Port.GridBox.gain_absolute
