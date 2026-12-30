import ImpactGridBoxRemainder

/-!
Transcendence at a positive rational decay time follows by clearing its
denominator. This rules out exact cancellation against any rational
polynomial in the one-step decay factor.
-/
namespace Kasumi.Impact.Port.GridBox
open Polynomial Filter
open scoped BigOperators

theorem clock_power (i : ℕ) :
    Complex.exp (clockRoot i) = Complex.exp (-1) ^ (i+1) := by
  rw [←Complex.exp_nat_mul,clockRoot]
  push_cast
  ring_nf

theorem unit_decay : Transcendental ℤ (Real.exp (-1)) := by
  intro h
  obtain ⟨f,hf,he⟩ := h.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_iff_ne_zero.mpr (Real.exp_pos _).ne')
  rw [f.as_sum_range_C_mul_X_pow,map_sum,Finset.sum_range_succ'] at he
  simp only [map_mul,map_pow,aeval_C,aeval_X,eq_intCast,map_intCast,pow_zero,mul_one] at he
  apply exponential_independence f.natDegree (fun i => f.coeff (i+1)) hf
  have hc := congrArg Complex.ofReal (eq_neg_of_add_eq_zero_left he)
  simpa only [clock_power,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_intCast] using hc

theorem den_mul {t : ℚ} (ht : 0 < t) : (t.den:ℝ)*(t:ℝ) = t.num.natAbs := by
  have h₀ : (t.den:ℚ) ≠ 0 := (Nat.cast_pos.mpr t.den_pos).ne'
  have h₁ := (div_eq_iff h₀).mp (Rat.num_div_den t)
  have h₂ : (t.num:ℚ) = t.num.natAbs := by
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_pos.mpr ht).le]
  have he : (t.den:ℚ)*t = t.num.natAbs := by rw [mul_comm,←h₁,h₂]
  exact_mod_cast he

theorem rational_decay_int {t : ℚ} (ht : 0 < t) :
    Transcendental ℤ (Real.exp (-(t:ℝ))) := by
  intro h
  have ha := h.pow t.den
  rw [←Real.exp_nat_mul,mul_neg,den_mul ht,←mul_neg_one,Real.exp_nat_mul] at ha
  exact unit_decay.pow (Int.natAbs_pos.mpr (Rat.num_pos.mpr ht).ne') ha

theorem rational_extension : Algebra.IsAlgebraic ℤ ℚ := by
  refine ⟨fun t => ?_⟩
  let f : ℤ[X] := C (t.den:ℤ) * X - C t.num
  have hf : f.coeff 1 ≠ 0 := by
    unfold f
    rw [coeff_sub,coeff_C_mul_X,coeff_C]
    simp [t.den_pos.ne']
  refine ⟨f,fun h => hf (by rw [h,coeff_zero]),?_⟩
  simp only [f,map_sub,map_mul,aeval_X,aeval_C,eq_intCast,Int.cast_natCast,map_natCast,map_intCast]
  have h := (div_eq_iff (Nat.cast_pos.mpr t.den_pos : (0:ℚ) < t.den).ne').mp
    (Rat.num_div_den t)
  rw [mul_comm,←h,sub_self]

theorem rational_decay {t : ℚ} (ht : 0 < t) :
    Transcendental ℚ (Real.exp (-(t:ℝ))) := by
  letI := rational_extension
  exact (rational_decay_int ht).extendScalars ℚ

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.clock_power
#print axioms Kasumi.Impact.Port.GridBox.unit_decay
#print axioms Kasumi.Impact.Port.GridBox.den_mul
#print axioms Kasumi.Impact.Port.GridBox.rational_decay_int
#print axioms Kasumi.Impact.Port.GridBox.rational_extension
#print axioms Kasumi.Impact.Port.GridBox.rational_decay
