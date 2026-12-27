import FiniteWidthPotential

/-! Multiplying the width derivative by the width gives a new antidifference. Its jump vanishes at all the interior extrema and at zero. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem move_power (a x : ℝ) (i : ℕ) :
    x*((derivative (C a * X^i)).eval x)=a*(i:ℝ)*x^i := by
  rw [derivative_C_mul_X_pow,eval_mul,eval_C,eval_pow,eval_X]
  cases i with
  | zero => simp
  | succ i => rw [Nat.add_sub_cancel,pow_succ];ring

theorem motion_jump (n : ℕ) (r : ℝ) : jump (motion n r)=X*derivative (target n r) := by
  rw [motion,jump_sum]
  conv_rhs => rw [polynomial_sum (target_width _ _),derivative_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_pow,eval_C,eval_X,eval_mul,eval_X,move_power,target,zoom_coeff]

theorem motion_endpoint (n : ℕ) (r : ℝ) :
    (derivative (motion n r)).eval 1 = r*(derivative (threshold n)).eval r := by
  rw [motion,threshold,derivative_sum,derivative_sum,eval_finset_sum,eval_finset_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [move_power,derivative_C_mul,eval_mul,eval_C]
  ring

theorem motion_top (hn : 1≤n) (r : ℝ) :
    (derivative (motion n r)).coeff n = sign n*(4^n/2)*r^n*n := by
  rw [coeff_derivative,←jump_top (motion_width ..),motion_jump]
  cases n with
  | zero => omega
  | succ k =>
    rw [coeff_X_mul,coeff_derivative,target_top hn,Nat.cast_add,Nat.cast_one]

theorem field_not_constant (hn : 1≤n) (hr : 0<r) :
    (field n r).natDegree=n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (field_width ..)
  rw [field_top hn,sign];exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by positivity)

theorem motion_degree (hn : 1≤n) (hr : 0<r) :
    (derivative (motion n r)).natDegree=n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_derivative_le _).trans
    (Nat.sub_le_iff_le_add.mpr (motion_width ..)))
  rw [motion_top hn,sign]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by positivity))
    (by positivity)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.move_power
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.motion_jump
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.motion_endpoint
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.motion_top
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_not_constant
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.motion_degree
