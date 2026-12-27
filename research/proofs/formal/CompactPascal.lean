import TransferScale

/-! Consecutive denominator coefficients satisfy a rational recurrence even at and beyond the last nonzero coefficient. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

def column (N j : ℕ) := (col N j:ℝ)
def entries (N j : ℕ) := (coef N j:ℝ)
def rate (N j : ℕ) := ((N:ℝ)^2-(j:ℝ)^2) *
    (2*(N:ℝ)^2+j+1)/(2*(2*j+3)*(2*(N:ℝ)^2+j))

theorem limit_col (h : N≤j) : column N j=0 := by
  unfold column col
  rw [Nat.choose_eq_zero_of_lt (by omega : N+j<2*j+1),Nat.cast_zero]

theorem limit_coef (h : N<j) : entries N j=0 := by
  cases j with
  | zero => omega
  | succ i =>
    simp only [entries,coef,term,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change column N i + 4 * column N (i+1)=0
    rw [limit_col (by omega : N≤ i),limit_col (by omega : N≤ i+1)];ring

theorem cross_col (N j : ℕ) :
    column N (j+1)*(2*(j:ℝ)+2)*(2*j+3)=column N j*((N:ℝ)^2-(j+1:ℝ)^2) := by
  by_cases hh : N≤j
  · rw [limit_col (by omega : N≤j+1),limit_col hh];ring
  have he : ((N+(j+1)).choose (2*(j+1)+1))*(2*j+3)*(2*j+2) =
      col N j*(N+j+1)*(N+j-(2*j+1)) := by
    rw [show N+(j+1)=N+j+1 by omega,show 2*(j+1)+1=2*j+2+1 by omega,
        ←Nat.succ_mul_choose_eq]
    rw [Nat.mul_assoc,Nat.choose_succ_right_eq,col,Nat.succ_eq_add_one]
    ring
  have ht : ((N:ℝ)+j-(2*j+1)) * (↑(col N j) * (N+(j:ℝ)+1)) =
      column N (j+1)*(2*j+3)*(2*j+2) := by
    have hf := congrArg (fun x : ℕ => (x:ℝ)) he
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 2*j+1≤N+j),
      Nat.cast_ofNat,Nat.cast_one] at hf
    rw [mul_comm,←hf]
    rfl
  unfold column
  unfold column at ht
  linear_combination -ht

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.limit_col
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.limit_coef
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.cross_col
