import FiniteWidthIntegral
import FiniteWidthMirror

/-! The polynomial antidifference and its derivative. The endpoint value is itself a polynomial in the scaled width. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

def potential (n : ℕ) (r : ℝ) :=
  ∑ i ∈ Finset.range (n+1), C ((mirror n).coeff i*r^i) * stair i

def field (n : ℕ) (r : ℝ) := derivative (potential n r)

def threshold (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), C ((mirror n).coeff i*(derivative (stair i)).eval 1)*X^i

def motion (n : ℕ) (r : ℝ) :=
  ∑ i ∈ Finset.range (n+1), C ((mirror n).coeff i*r^i*i) * stair i

theorem potential_width (n : ℕ) (r : ℝ) : (potential n r).natDegree≤n+1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le ..).trans ((undo_width ..).trans
    (Nat.add_le_add_right (Nat.le_of_lt_succ (mem_range.mp hi)) _))

theorem field_width (n : ℕ) (r : ℝ) : (field n r).natDegree≤n :=
  (natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr (potential_width n r))

theorem motion_width (n : ℕ) (r : ℝ) : (motion n r).natDegree≤n+1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le ..).trans ((undo_width ..).trans
    (Nat.add_le_add_right (Nat.le_of_lt_succ (mem_range.mp hi)) _))

theorem anchored (n : ℕ) (r : ℝ) : (potential n r).eval 0=0 := by
  simp [potential,eval_finset_sum,stair,undo_zero]

theorem jump_sum (f : ℕ → ℝ) (n : ℕ) :
    jump (∑ i ∈ Finset.range (n+1), C (f i)*stair i) =
      ∑ i ∈ Finset.range (n+1), C (f i)*X^i := by
  apply Polynomial.funext
  intro x
  simp only [value_jump,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,
    ←Finset.sum_sub_distrib,←mul_sub,stair_value]

theorem equation (n : ℕ) (r : ℝ) : jump (potential n r) = target n r := by
  rw [potential,jump_sum]
  conv_rhs => rw [polynomial_sum (target_width _ _)]
  simp only [target,zoom_coeff]

theorem field_equation (n : ℕ) (r : ℝ) :
    jump (field n r)=derivative (target n r) := by rw [field,jump_deriv,equation]

theorem endpoint (n : ℕ) (r : ℝ) :
    (field n r).eval 1=(threshold n).eval r := by
  simp only [field,potential,threshold,derivative_sum,derivative_C_mul,eval_finset_sum,
    eval_mul,eval_C,eval_pow,eval_X]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem potential_top (hn : 1≤n) (r : ℝ) :
    (potential n r).coeff (n+1)=sign n*(4^n/2)*r^n/(n+1:ℝ) := by
  rw [eq_div_iff (by positivity),←jump_top (potential_width ..),equation,target_top hn]

theorem field_top (hn : 1≤n) (r : ℝ) :
    (field n r).coeff n=sign n*(4^n/2)*r^n := by
  rw [field,coeff_derivative,←jump_top (potential_width ..),equation,target_top hn]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.potential_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.motion_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.anchored
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.jump_sum
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.equation
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_equation
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.endpoint
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.potential_top
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_top
