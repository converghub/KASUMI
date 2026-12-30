import ImpactGridBoxOrigin
import ImpactGridBoxFactors

/-!
The sampled sink and the cut are rational functions of exp(−2h). For a
normalised gain below one, subtracting the cut also gives a value strictly
below the unnormalised decrement.
-/
namespace Kasumi.Impact.Port.GridBox
open Polynomial Filter
open scoped BigOperators

variable {h : ℚ} {n : ℕ}

theorem decay_transcendental (hh : 0 < h) : Transcendental ℚ (P h) := by
  simpa only [P,Rat.cast_mul,Rat.cast_ofNat] using
    rational_decay (show (0:ℚ) < 2*h by positivity)

theorem normalization_pos {t : ℝ} (ht : 0 < t) (hn : 0 < n) : 0 < 1-P t^n :=
  sub_pos.mpr (pow_lt_one₀ (pressure ht).1.le (pressure ht).2 hn.ne')

theorem clock_identity {t : ℝ} (ht : 0 < t) : cut t * (1-P t) = (2*t)*P t := by
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity))
  rw [cut,P,Real.exp_neg]
  field_simp

theorem clock_bound {t : ℝ} (ht : 0 < t) : P t ≤ cut t := by
  apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr (pressure ht).2)).mp
  rw [clock_identity ht,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by rw [P]; linarith only [Real.add_one_le_exp (-(2*t))]) (pressure ht).1.le

theorem cut_transcendental (hh : 0 < h) : Transcendental ℚ (cut h) := by
  have ht : (0:ℝ) < h := Rat.cast_pos.mpr hh
  refine origin_test (decay_transcendental hh) (C (2*h)*X) (1-X) ?_ ?_
  · simpa only [map_sub,map_one,map_mul,aeval_X,aeval_C,eq_ratCast,map_ratCast,
      Rat.cast_mul,Rat.cast_ofNat] using clock_identity ht
  simpa only [map_sub,map_one,map_mul,aeval_X,sub_zero,mul_one,mul_zero] using
    (cut_interval ht).1.ne'

theorem drain_transcendental (hh : 0 < h) (hn : 0 < n) :
    Transcendental ℚ (cut h*(1-P h^n)) := by
  have ht : (0:ℝ) < h := Rat.cast_pos.mpr hh
  refine origin_test (decay_transcendental hh) (C (2*h)*X*(1-X^n)) (1-X) ?_ ?_
  · simp only [map_sub,map_one,map_mul,map_pow,aeval_X,aeval_C,eq_ratCast,map_ratCast,
      Rat.cast_mul,Rat.cast_ofNat]
    rw [mul_right_comm,clock_identity ht]
  simpa only [map_sub,map_one,map_mul,aeval_X,sub_zero,mul_one,mul_zero,zero_mul] using
    (mul_pos (cut_interval ht).1 (normalization_pos ht hn)).ne'

theorem difference_transcendental (hh : 0 < h) (hn : 0 < n) {y : ℝ}
    (hy : y < 1) {q : ℚ} (he : y*(1-P h^n) = (q:ℝ)) :
    Transcendental ℚ (y-cut h) := by
  have ht : (0:ℝ) < h := Rat.cast_pos.mpr hh
  refine origin_test (decay_transcendental hh)
    (C q*(1-X)-C (2*h)*X*(1-X^n)) ((1-X)*(1-X^n)) ?_ ?_
  · simp only [map_sub,map_one,map_mul,map_pow,aeval_X,aeval_C,eq_ratCast,map_ratCast,
      Rat.cast_mul,Rat.cast_ofNat]
    rw [←he,←clock_identity ht]
    ring
  have hl := mul_lt_mul_of_pos_right hy (pow_pos (pressure ht).1 n)
  have hu := (pow_le_of_le_one (pressure ht).1.le (pressure ht).2.le hn.ne').trans
    (clock_bound ht)
  simp only [map_sub,map_one,map_mul,map_pow,aeval_X,aeval_C,eq_ratCast,map_ratCast,
    zero_pow hn.ne',mul_zero,zero_mul,sub_zero,mul_one]
  exact ne_of_lt (by linarith only [hl,hu,he])

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.decay_transcendental
#print axioms Kasumi.Impact.Port.GridBox.normalization_pos
#print axioms Kasumi.Impact.Port.GridBox.clock_identity
#print axioms Kasumi.Impact.Port.GridBox.clock_bound
#print axioms Kasumi.Impact.Port.GridBox.cut_transcendental
#print axioms Kasumi.Impact.Port.GridBox.drain_transcendental
#print axioms Kasumi.Impact.Port.GridBox.difference_transcendental
