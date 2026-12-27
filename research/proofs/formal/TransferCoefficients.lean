import TransferPascal

/-! Strictly positive coefficients of the denominator in increasing powers of inverse depth. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}


def term (N j : ℕ) := col N j + 4*col N (j+1)
def coef (N : ℕ) : ℕ → ℕ
  | 0 => 4*N
  | j+1 => term N j

theorem positive (hj : k<N) : 0 < term N k :=
  Nat.add_pos_left (Nat.choose_pos (by omega : 2*k+1≤N+k)) _

theorem base_term (N : ℕ) : col N 0=N := by simp [col]

theorem result_sum (N : ℕ) (t : ℝ) :
    result t N=4*(N:ℝ)+∑ j∈Finset.range N, (term N j:ℝ)*t^(j+1) := by
  have hu : u N t=∑ j∈Finset.range N, (col N j:ℝ)*t^j := by
    rw [u,Finset.sum_range_succ,dead,Nat.cast_zero,zero_mul,add_zero]
  rw [result,registers]
  dsimp only
  rw [add_mul,hu,←hu]
  have h1 : t*u N t=∑ j∈Finset.range N, (col N j:ℝ)*t^(j+1) := by
    rw [hu,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1,u,Finset.sum_range_succ',base_term,pow_zero,mul_one,mul_add,Finset.mul_sum]
  simp only [term,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc,Finset.sum_add_distrib]
  ring

theorem polynomial (N : ℕ) (t : ℝ) :
    result t N=∑ j∈Finset.range (N+1), (coef N j:ℝ)*t^j := by
  rw [result_sum,Finset.sum_range_succ' _ N]
  simp only [coef,Nat.cast_mul,Nat.cast_ofNat,pow_zero,mul_one,add_comm]

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.positive
#print axioms Kasumi.Buried.Moment.Higher.Transfer.base_term
#print axioms Kasumi.Buried.Moment.Higher.Transfer.result_sum
#print axioms Kasumi.Buried.Moment.Higher.Transfer.polynomial
