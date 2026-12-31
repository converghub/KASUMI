import quad_numeric_common
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! A finite arctangent polynomial with a derivative remainder. No infinite
series, complex branch choice or estimate of pi enters the rational rule. -/

namespace Kasumi.Quadrature.Numeric

open Finset

noncomputable def oddSum (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range n, (-1:ℝ)^k * x^(2*k+1) / ((2*k+1:ℕ):ℝ)

theorem oddSum_zero (n : ℕ) : oddSum n 0 = 0 := by
  simp [oddSum]

theorem oddSum_step (n : ℕ) (x : ℝ) :
    oddSum (n+1) x = oddSum n x + (-1:ℝ)^n * x^(2*n+1) / ((2*n+1:ℕ):ℝ) :=
  sum_range_succ _ _

theorem oddTerm_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (-1:ℝ)^n * y^(2*n+1) / ((2*n+1:ℕ):ℝ))
      ((-x^2)^n) x := by
  convert ((hasDerivAt_pow (2*n+1) x).const_mul ((-1:ℝ)^n)).div_const ((2*n+1:ℕ):ℝ) using 1
  rw [show (2*n+1)-1 = 2*n by omega, show -x^2 = (-1)*x^2 by ring, mul_pow, ← pow_mul]
  field_simp
  ring

theorem odd_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => Real.arctan y - oddSum n y)
      ((-x^2)^n / (1+x^2)) x := by
  induction n with
  | zero => simpa [oddSum] using Real.hasDerivAt_arctan x
  | succ n ih =>
    simp_rw [oddSum_step,← sub_sub]
    convert ih.sub (oddTerm_deriv n x) using 1
    rw [pow_succ]
    field_simp
    ring

theorem odd_remainder (n : ℕ) (x : ℝ) :
    |Real.arctan x - oddSum n x| ≤ |x|^(2*n+1) := by
  let f (y : ℝ) := Real.arctan y - oddSum n y
  have hder (y : ℝ) : HasDerivAt f ((-y^2)^n / (1+y^2)) y := odd_deriv n y
  have h (y : ℝ) (hy : y ∈ Set.Icc (-|x|) |x|) : ‖deriv f y‖ ≤ |x|^(2*n) := by
    have he : |y| ≤ |x| := abs_le.mpr hy
    rw [(hder y).deriv, Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1+y^2 by positivity),
      abs_pow,abs_neg,abs_pow,← pow_mul]
    exact (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg y))).trans
      (pow_le_pow_left₀ (abs_nonneg _) he _)
  have hz := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => (hder y).differentiableAt)
    h (convex_Icc _ _) (abs_le.mp (show |(0:ℝ)| ≤ |x| by simp))
      (abs_le.mp (le_refl |x|))
  simpa [f, oddSum_zero, Real.norm_eq_abs, pow_succ] using hz

noncomputable def oddTail (n : ℕ) (x y : ℝ) :=
  oddSum n x + (-x^2)^n*y

theorem oddTail_step (n : ℕ) (x y : ℝ) :
    oddTail (n+1) x y = oddTail n x (x/((2*n+1:ℕ):ℝ)-x^2*y) := by
  rw [oddTail,oddTail,oddSum_step,pow_succ (a:=-x^2),pow_succ (a:=x),
    show -x^2 = (-1)*x^2 by ring,mul_pow,← pow_mul]
  ring

theorem oddTail_diff (n : ℕ) (x y z : ℝ) :
    |oddTail n x y - oddTail n x z| = (x^2)^n*|y-z| := by
  rw [oddTail,oddTail,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_pow,abs_neg,
    abs_of_nonneg (sq_nonneg _)]

/-- The recursion works from high degree down to low degree. -/
def oddHorner (d : ℕ) (r : ℚ) : ℕ → ℚ → ℚ
  | 0, y => y
  | k+1, y => oddHorner d r k (down d (r/((2*k+1:ℕ):ℚ)-r^2*y))

theorem oddHorner_error (d : ℕ) {r : ℚ} (hr : |r| ≤ 1/2) (n : ℕ) (y : ℚ) :
    |oddTail n r y - oddHorner d r n y| ≤ 3/2 * (1 - ((r:ℝ)^2)^n) * quantum d := by
  have hs : (r:ℝ)^2 ≤ 1/4 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at h
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)
  induction n generalizing y with
  | zero => simp [oddTail, oddSum, oddHorner]
  | succ k ih =>
    let u : ℚ := r/((2*k+1:ℕ):ℚ)-r^2*y
    have e : (u:ℝ) = (r:ℝ)/((2*k+1:ℕ):ℝ)-(r:ℝ)^2*y := by
      unfold u
      push_cast
      rfl
    rw [oddTail_step,← e,oddHorner]
    refine (abs_sub_le _ (oddTail k r (down d u)) _).trans
      ((add_le_add le_rfl (ih _)).trans ?_)
    rw [oddTail_diff,pow_succ ((r:ℝ)^2) k]
    have hk : 0 ≤ ((r:ℝ)^2)^k := by positivity
    refine (add_le_add (mul_le_mul_of_nonneg_left (down_spec _ _) hk) le_rfl).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (quantum_pos d).le
    linarith [mul_le_mul_of_nonneg_left hs hk]

theorem oddTail_bound {r : ℚ} {d n s : ℕ} (hr : |r| ≤ 1/2^s)
    (hn : d+1 ≤ s*(2*n+1)) : |(r:ℝ)|^(2*n+1) ≤ quantum (d+1) := by
  have h := Rat.cast_le (K:=ℝ) |>.mpr hr
  push_cast at h
  refine (pow_le_pow_left₀ (abs_nonneg _) h (2*n+1)).trans ?_
  rw [div_pow,one_pow,←pow_mul]
  exact quantum_order hn

theorem odd_eval_spec {r : ℚ} {n s : ℕ} (j : ℕ) (hr : |r| ≤ 1/2^s)
    (hs : 1 ≤ s) (hn : j+4+1 ≤ s*(2*n+1)) :
    |Real.arctan r - oddHorner (j+4) r n 0| ≤ quantum (j+3) := by
  have hu : |r| ≤ 1/2 := hr.trans <|
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have h := oddHorner_error (j+4) hu n 0
  rw [Rat.cast_zero,oddTail,mul_zero,add_zero] at h
  have h₁ := (odd_remainder n r).trans (oddTail_bound hr hn)
  have h₂ : 3/2 * (1 - ((r:ℝ)^2)^n) * quantum (j+4) ≤ 3/2 * quantum (j+4) :=
    mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))) (quantum_pos _).le
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ (h.trans h₂)).trans ?_)
  linarith [quantum_succ (j+3),quantum_succ (j+4)]

/-- Integer evaluation. The quotient is the floor even when the residual
and the current numerator are negative. -/
def fixedOdd (a b : ℤ) (c : ℕ) : ℕ → ℤ → ℤ
  | 0, z => z
  | k+1, z =>
    let t := 2*k+1
    fixedOdd a b c k ((a - b*z*t) / ((c*t:ℕ):ℤ))

theorem fixed_odd_step (d k : ℕ) (r : ℚ) (z : ℤ) :
    unpack d ((r.num*r.den*2^d - r.num^2*z*(↑(2*k+1:ℕ):ℤ)) /
        ((r.den^2*(2*k+1):ℕ):ℤ)) =
      down d (r/((2*k+1:ℕ):ℚ)-r^2*unpack d z) := by
  have he : (r/((2*k+1:ℕ):ℚ)-r^2*unpack d z)*2^d =
      ((r.num*r.den*2^d - r.num^2*z*(↑(2*k+1:ℕ):ℤ):ℤ):ℚ) /
        ((r.den^2*(2*k+1):ℕ):ℚ) := by
    unfold unpack
    push_cast
    have h : (r.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    conv_lhs => rw [← Rat.num_div_den r]
    field_simp
    ring
  rw [down,he,Rat.floor_intCast_div_natCast]
  rfl

theorem fixed_odd_eq (d k : ℕ) (r : ℚ) (z : ℤ) :
    unpack d (fixedOdd (r.num*r.den*2^d) (r.num^2) (r.den^2) k z) =
      oddHorner d r k (unpack d z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [fixedOdd,ih,fixed_odd_step,oddHorner]

def oddEval (d n : ℕ) (r : ℚ) :=
  unpack d (fixedOdd (r.num*r.den*2^d) (r.num^2) (r.den^2) n 0)

theorem oddEval_eq (d n : ℕ) (r : ℚ) : oddEval d n r = oddHorner d r n 0 := by
  rw [oddEval,fixed_odd_eq,unpack_zero]

/-- Approximation to the constant angle reused up to three times. -/
def reference (j : ℕ) := oddEval (j+4) ((j+5)/2) (1/2)

/-- Up to four bits per odd Taylor term on the reduced interval. -/
def residual (r : ℚ) (j : ℕ) := oddEval (j+4) ((j+6)/4) r

theorem reference_spec (j : ℕ) : |Real.arctan (1/2) - reference j| ≤ quantum (j+3) := by
  rw [reference,oddEval_eq]
  have h := odd_eval_spec (s:=1) (n:=(j+5)/2) (r:=1/2) j (by rw [abs_of_pos (by norm_num), pow_one]) le_rfl (by omega)
  push_cast at h
  exact h

theorem residual_spec {r : ℚ} (j : ℕ) (h : |r| ≤ 1/4) :
    |Real.arctan r - residual r j| ≤ quantum (j+3) := by
  rw [residual,oddEval_eq]
  apply odd_eval_spec (s:=2)
  · norm_num
    exact h
  · decide
  · omega

end Kasumi.Quadrature.Numeric

#print axioms Kasumi.Quadrature.Numeric.oddSum_zero
#print axioms Kasumi.Quadrature.Numeric.oddSum_step
#print axioms Kasumi.Quadrature.Numeric.oddTerm_deriv
#print axioms Kasumi.Quadrature.Numeric.odd_deriv
#print axioms Kasumi.Quadrature.Numeric.odd_remainder
#print axioms Kasumi.Quadrature.Numeric.oddTail_step
#print axioms Kasumi.Quadrature.Numeric.oddTail_diff
#print axioms Kasumi.Quadrature.Numeric.oddHorner_error
#print axioms Kasumi.Quadrature.Numeric.oddTail_bound
#print axioms Kasumi.Quadrature.Numeric.odd_eval_spec
#print axioms Kasumi.Quadrature.Numeric.fixed_odd_step
#print axioms Kasumi.Quadrature.Numeric.fixed_odd_eq
#print axioms Kasumi.Quadrature.Numeric.oddEval_eq
#print axioms Kasumi.Quadrature.Numeric.reference_spec
#print axioms Kasumi.Quadrature.Numeric.residual_spec
