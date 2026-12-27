import BuriedFVSeries

/-! The numerator with ε = 0 is a subsolution after multiplication by the integrating factor. With ε = 1 it is a supersolution. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def allowance (n : ℕ) (x : ℝ) :=
  (n+1:ℝ)*x^n + (n+2:ℝ)*x^(n+1)+2*x^(n+2)
def numerator (n : ℕ) (ε x : ℝ) := (1-x)*poly n x + ε*x^(n+1)
def rational (n : ℕ) (ε x : ℝ) := numerator n ε x / (1+x)
def relative (n : ℕ) (ε x : ℝ) := exp (2*x)*rational n ε x
def relativeRate (n : ℕ) (ε x : ℝ) :=
  exp (2*x)*(ε*allowance n x-debt n x)/(1+x)^2

variable (n : ℕ) (ε : ℝ) {x : ℝ} (hx : 0 ≤ x)

theorem relative_start : relative n ε 0 = 1 := by
  simp [relative,rational,numerator,at_start]

include hx
theorem debt_range : 0 ≤ debt n x ∧ debt n x ≤ allowance n x := by
  obtain ⟨hn,hu⟩ := c_bounds n
  obtain ⟨hm,hv⟩ := c_bounds (n+1)
  obtain ⟨hl,hw⟩ := c_bounds (n+2)
  unfold debt allowance
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ (n+1:ℝ)*x^n by positivity),
    mul_le_mul_of_nonneg_right hw (show 0 ≤ (n+2:ℝ)*x^(n+1) by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ x^(n+2) by positivity)]

theorem relative_deriv : HasDerivAt (relative n ε) (relativeRate n ε x) x := by
  have hi := hasDerivAt_id' x
  have hp := (hi.const_sub 1).mul (slope_poly n x)
  have hn := hp.add ((hi.pow (n+1)).const_mul ε)
  convert ((hi.const_mul (2:ℝ)).exp).mul
    (hn.div (hi.const_add 1) (show 1+x ≠ 0 by positivity)) using 1
  unfold relativeRate allowance
  push_cast
  simp only [Nat.add_sub_cancel,pow_succ]
  field_simp
  linear_combination -exp (2*x)*(1+x)^3*poly_residual n x

theorem lower_rel : relative n 0 x ≤ 1 := by
  have hh := PhaseODE.ordered (f:=fun r => -relative n 0 r)
    (r:=fun r => -relativeRate n 0 r) hx
    (fun r hr => (relative_deriv n 0 hr.1).neg) (by
      intro r hr
      rw [neg_nonneg,relativeRate,zero_mul,zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (exp_pos _).le (neg_nonpos.mpr (debt_range n hr.1).1)) (sq_nonneg _))
  simpa only [neg_le_neg_iff,relative_start] using hh

theorem upper_rel : 1 ≤ relative n 1 x := by
  conv_lhs => rw [←relative_start n 1]
  refine PhaseODE.ordered (f:=relative n 1) (r:=relativeRate n 1) hx
    (fun _ hr => relative_deriv n 1 hr.1) ?_
  intro r hr
  rw [relativeRate,one_mul]
  exact div_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (debt_range n hr.1).2))
    (sq_nonneg _)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.relative_start
#print axioms Kasumi.BuriedFV.debt_range
#print axioms Kasumi.BuriedFV.relative_deriv
#print axioms Kasumi.BuriedFV.lower_rel
#print axioms Kasumi.BuriedFV.upper_rel
