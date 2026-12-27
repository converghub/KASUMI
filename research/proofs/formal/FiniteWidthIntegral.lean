import FiniteWidthTriangular

/-! A normalized antidifference for every real polynomial, constructed by eliminating the largest remaining power. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

def leader (n : ℕ) (p : ℝ[X]) := C (p.coeff n/(n+1:ℝ))*X^(n+1)

def undo : ℕ → ℝ[X] → ℝ[X]
  | 0,p => leader 0 p
  | n+1,p => leader (n+1) p + undo n (p-jump (leader (n+1) p))

theorem leader_width (n : ℕ) (p : ℝ[X]) : (leader n p).natDegree≤n+1 :=
  natDegree_C_mul_X_pow_le ..

theorem leader_top (n : ℕ) (p : ℝ[X]) :
    (jump (leader n p)).coeff n = p.coeff n := by
  rw [jump_top (leader_width ..),leader,coeff_C_mul_X_pow,if_pos rfl,div_mul_cancel₀ _ (by positivity)]

theorem reduced_width (h : p.natDegree≤n+1) :
    (p-jump (leader (n+1) p)).natDegree≤n := by
  refine lose_top ((natDegree_sub_le ..).trans
    (max_le h (jump_lower (leader_width ..)))) ?_
  rw [coeff_sub,leader_top,sub_self]

theorem undo_exact (h : p.natDegree≤n) : jump (undo n p)=p := by
  induction n generalizing p with
  | zero =>
    conv_rhs => rw [eq_C_of_natDegree_le_zero h]
    simp [undo,leader,jump,mul_comp,mul_add]
  | succ n ih =>
    rw [undo,jump_add,ih (reduced_width h),add_sub_cancel]

theorem undo_width (p : ℝ[X]) (n : ℕ) : (undo n p).natDegree≤n+1 := by
  induction n generalizing p with
  | zero => exact leader_width ..
  | succ n ih =>
    rw [undo]
    exact (natDegree_add_le ..).trans (max_le (leader_width ..)
      ((ih _).trans (Nat.le_succ _)))

theorem undo_zero (p : ℝ[X]) (n : ℕ) : (undo n p).eval 0=0 := by
  induction n generalizing p with
  | zero => simp [undo,leader]
  | succ n ih =>
    rw [undo,eval_add,ih,leader]
    simp

def stair (n : ℕ) := undo n (X^n)

theorem stair_equation (n : ℕ) : jump (stair n)=X^n :=
  undo_exact (by simp)

theorem stair_value (n : ℕ) (x : ℝ) :
    (stair n).eval (x+1) - (stair n).eval x = x^n := by
  rw [←value_jump,stair_equation,eval_pow,eval_X]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.leader_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.leader_top
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.reduced_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.undo_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.undo_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.undo_zero
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.stair_equation
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.stair_value
