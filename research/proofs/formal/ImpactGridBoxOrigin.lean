import ImpactGridBoxTranscendence
import Mathlib.Data.Real.Irrational

/-!
A rational-function certificate. If the polynomial relation determining
a value at a transcendental input fails at zero, the value must itself be
transcendental. This avoids explicit polynomial degree computations.
-/
namespace Kasumi.Impact.Port.GridBox
open Polynomial Filter
open scoped BigOperators

variable {x z : ℝ} {n : ℕ}

theorem origin_test (hz : Transcendental ℚ z) (A B : ℚ[X])
    (he : x * aeval z B = aeval z A)
    (hn : x * aeval (0:ℝ) B ≠ aeval (0:ℝ) A) : Transcendental ℚ x := by
  intro hx
  let K := Subalgebra.algebraicClosure ℚ ℝ
  let y : K := ⟨x,hx⟩
  let f := C y * B.map (algebraMap ℚ K) - A.map (algebraMap ℚ K)
  have hf (t : ℝ) : aeval t f = x * aeval t B - aeval t A := by
    simp only [f,map_sub,map_mul,aeval_C,aeval_map_algebraMap]
    rfl
  have hm : aeval z f = 0 := by rw [hf,he,sub_self]
  have hp := transcendental_iff.mp hz.subalgebraAlgebraicClosure f hm
  apply hn
  rw [←sub_eq_zero,←hf,hp,map_zero]

theorem affine_test (hz : Transcendental ℚ z) {a : ℚ} (ha : a ≠ 0) (b : ℚ) :
    Transcendental ℚ ((a:ℝ)*z+b) := by
  refine origin_test hz (C a * X + C b) 1 ?_ ?_
  · simp only [map_one,mul_one,map_add,map_mul,aeval_X,aeval_C,eq_ratCast,map_ratCast]
  simp only [map_one,mul_one,map_add,map_mul,aeval_X,aeval_C,eq_ratCast,map_ratCast,
    mul_zero,zero_add]
  exact fun he => (mul_ne_zero (Rat.cast_ne_zero.mpr ha) hz.irrational.ne_zero)
    (add_right_cancel (he.trans (zero_add _).symm))

theorem ratio_test (hz : Transcendental ℚ z) (hn : 0 < n)
    (he : x*(1-z^n) ≠ 0) {q : ℚ} (hq : x*(1-z^n) = (q:ℝ)) :
    Transcendental ℚ x := by
  refine origin_test hz (C q) (1-X^n) ?_ ?_
  · simpa only [map_sub,map_one,map_pow,aeval_X,aeval_C,eq_ratCast,map_ratCast] using hq
  simp only [map_sub,map_one,map_pow,aeval_X,zero_pow hn.ne',sub_zero,mul_one,
    aeval_C,eq_ratCast,map_ratCast]
  intro hw
  have h₁ : x ≠ 0 := left_ne_zero_of_mul he
  exact (mul_ne_zero h₁ (pow_ne_zero n hz.irrational.ne_zero))
    (by linarith only [hq,hw] : x*z^n = 0)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.origin_test
#print axioms Kasumi.Impact.Port.GridBox.affine_test
#print axioms Kasumi.Impact.Port.GridBox.ratio_test
