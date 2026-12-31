import quad_window_exact

/-! Integrals of the quartic against an exponential and a quadratic.
Only the values of the exponential at opposite endpoints are needed. -/
noncomputable section

namespace Kasumi.Drive.Window
open General Coupled Set Metric MeasureTheory

variable {R : ℝ}

theorem local_integral {f g : ℝ → ℝ} (hr : 0 < R) (hf : Continuous f)
    (d : ∀ t, |t| ≤ R → HasDerivAt g (f t * bump R t) t) :
    (∫ t, f t * bump R t) = g R - g (-R) := by
  have hl : -R ≤ R := by linarith
  have hz : ∀ t ∉ Ioc (-R) R, f t * bump R t = 0 := by
    intro t ht
    have ht' : R ≤ |t| := by
      by_contra! hn
      exact ht ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
    rw [bump_vanish hr ht',mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← intervalIntegral.integral_of_le hl]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le hl]
    exact fun t ht => d t (abs_le.mpr ht)
  exact (hf.mul (bump_smooth R).continuous).intervalIntegrable _ _

theorem second_integral (hr : 0 < R) : (∫ t, t^2 * bump R t) = 16*R^3/105 := by
  let g := fun t : ℝ => t^3/3 - (2/(5*R^2))*t^5 + (1/(7*R^4))*t^7
  have d (t : ℝ) (ht : |t| ≤ R) : HasDerivAt g (t^2 * bump R t) t := by
    rw [bump_interior hr ht]
    have j := hasDerivAt_id' t
    have e := (((j.pow 3).div_const 3).sub ((j.pow 5).const_mul (2/(5*R^2)))).add
      ((j.pow 7).const_mul (1/(7*R^4)))
    convert e using 1
    norm_num
    field_simp
    ring
  rw [local_integral (f := fun t => t^2) hr (continuous_id.pow 2) d]
  dsimp [g]
  field_simp
  ring

def polynomial (a u : ℝ) :=
  a^4*(1-u^2)^2 + 4*a^3*(u-u^3) + 4*a^2*(3*u^2-1) - 24*a*u + 24

def polyRate (a u : ℝ) :=
  a^4*(4*u^3-4*u) + 4*a^3*(1-3*u^2) + 24*a^2*u - 24*a

theorem polynomial_rate (a u : ℝ) : HasDerivAt (polynomial a) (polyRate a u) u := by
  have j := hasDerivAt_id' u
  have h := (((((((j.pow 2).const_sub 1).pow 2).const_mul (a^4)).add
    ((j.sub (j.pow 3)).const_mul (4*a^3))).add
    ((((j.pow 2).const_mul 3).sub_const 1).const_mul (4*a^2))).sub
    (j.const_mul (24*a))).add_const 24
  convert h using 1
  norm_num [polyRate]
  ring

def exponentialPrimitive (a u : ℝ) := Real.exp (a*u) * polynomial a u / a^5

theorem exponential_rate {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    HasDerivAt (exponentialPrimitive a) (Real.exp (a*u) * (1-u^2)^2) u := by
  have h := ((((hasDerivAt_id' u).const_mul a).exp).mul (polynomial_rate a u)).div_const (a^5)
  convert h using 1
  unfold polyRate polynomial
  field_simp
  ring

/-- Given evaluations at ±kR this formula uses only field operations.
It has a separate zero-frequency branch. -/
def expValue {K : Type*} [Field K] [DecidableEq K] (R k pos neg : K) :=
  let a := k*R
  if k = 0 then 16*R/15
  else 8*R / a^5 * (pos*(a^2-3*a+3) - neg*(a^2+3*a+3))

def moment (R k : ℝ) :=
  expValue R k (Real.exp (k*R)) (Real.exp (-(k*R)))

theorem moment_zero (R : ℝ) : moment R 0 = 16*R/15 := by
  simp [moment,expValue]

theorem exp_integral (hr : 0 < R) (k : ℝ) :
    (∫ t, Real.exp (k*t) * bump R t) = moment R k := by
  by_cases hk : k = 0
  · simp [hk,bump_integral hr,moment_zero]
  let g := fun t => R * exponentialPrimitive (k*R) (t/R)
  have d (t : ℝ) (ht : |t| ≤ R) : HasDerivAt g (Real.exp (k*t) * bump R t) t := by
    rw [bump_interior hr ht]
    have h := ((exponential_rate (mul_ne_zero hk hr.ne') _).comp t
      ((hasDerivAt_id' t).div_const R)).const_mul R
    convert h using 1
    rw [show k*R*(t/R) = k*t by field_simp; ac_rfl]
    field_simp
    ac_rfl
  have hc : Continuous (fun t : ℝ => Real.exp (k*t)) :=
    (continuous_const.mul continuous_id).rexp
  rw [local_integral hr hc d]
  dsimp [g,exponentialPrimitive,moment,expValue]
  rw [neg_div,div_self hr.ne',if_neg hk,mul_one,mul_neg_one]
  unfold polynomial
  ring

theorem cast_exp_value (r k p m : ℚ) :
    ((expValue r k p m : ℚ) : ℝ) = expValue (r:ℝ) (k:ℝ) (p:ℝ) (m:ℝ) := by
  by_cases hk : k = 0
  · simp [hk,expValue]
  simp [expValue,hk]

theorem moment_nonnegative (hr : 0 < R) (k : ℝ) : 0 ≤ moment R k := by
  rw [← exp_integral hr]
  exact integral_nonneg fun t => mul_nonneg (Real.exp_pos _).le (bump_range _ _).1

end Kasumi.Drive.Window

#print axioms Kasumi.Drive.Window.local_integral
#print axioms Kasumi.Drive.Window.second_integral
#print axioms Kasumi.Drive.Window.polynomial_rate
#print axioms Kasumi.Drive.Window.exponential_rate
#print axioms Kasumi.Drive.Window.moment_zero
#print axioms Kasumi.Drive.Window.exp_integral
#print axioms Kasumi.Drive.Window.cast_exp_value
#print axioms Kasumi.Drive.Window.moment_nonnegative
