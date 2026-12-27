import TransferValue

/-! Pascal expansions of both registers. The boundary coefficients are kept explicit for the rational algorithms. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

def col (N j : ℕ) := (N+j).choose (2*j+1)
def row (N j : ℕ) := (N+j).choose (2*j)
def u (N : ℕ) (t : ℝ) := ∑ j∈Finset.range (N+1), (col N j:ℝ)*t^j
def h (N : ℕ) (t : ℝ) := ∑ j∈Finset.range (N+1), (row N j:ℝ)*t^j

theorem dead (N : ℕ) : col N N=0 := Nat.choose_eq_zero_of_lt (by omega : N+N<2*N+1)

theorem pascal (N j : ℕ) : col (N+1) j = col N j + row N j := by
  rw [col,show N+1+j=N+j+1 by omega,Nat.choose_succ_succ']
  exact Nat.add_comm _ _

theorem even (N j : ℕ) :
    row (N+1) (j+1)=col (N+1) j+row N (j+1) := by
  rw [row,show 2*(j+1)=2*j+1+1 by omega,show N+1+(j+1)=N+1+j+1 by omega,
    Nat.choose_succ_succ',row,col,show 2*(j+1)=2*j+1+1 by omega,show N+(j+1)=N+1+j by omega]

theorem u_step (N : ℕ) (t : ℝ) : u (N+1) t=u N t+h N t := by
  rw [u,u,h,Finset.sum_range_succ _ (N+1),dead,Nat.cast_zero,zero_mul,
    add_zero,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pascal,Nat.cast_add,add_mul]

theorem h_step (N : ℕ) (t : ℝ) : h (N+1) t=h N t+t*u (N+1) t := by
  rw [h,h,u,Finset.sum_range_succ (fun j => (col (N+1) j:ℝ)*t^j) (N+1),
    dead,Nat.cast_zero,zero_mul,add_zero,Finset.mul_sum,
    Finset.sum_range_succ',Finset.sum_range_succ' (fun j => (row N j:ℝ)*t^j) N]
  simp only [even,Nat.cast_add,add_mul,Finset.sum_add_distrib,pow_succ]
  have hx : ∑ j∈Finset.range (N+1), (row N (j+1):ℝ)*(t^j*t) =
      ∑ j∈Finset.range N, (row N (j+1):ℝ)*(t^j*t) := by
    rw [Finset.sum_range_succ]
    have he : row N (N+1)=0 := Nat.choose_eq_zero_of_lt (by omega : N+(N+1)<2*(N+1))
    rw [he,Nat.cast_zero,zero_mul,add_zero]
  rw [hx]
  have hz (n : ℕ) : row n 0=1 := by simp [row]
  simp only [hz,Nat.cast_one,pow_zero,mul_one]
  have hh (j : ℕ) : ↑(col (N+1) j) * (t^j * t) = t * (↑(col (N+1) j)* t^j) := by ring
  simp_rw [hh]
  ring

theorem registers (N : ℕ) (t : ℝ) : state t 1 N=(u N t,h N t) := by
  induction N with
  | zero => simp [u,h,state,col,row]
  | succ n ih => rw [state,ih,h_step,u_step];simp

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.dead
#print axioms Kasumi.Buried.Moment.Higher.Transfer.pascal
#print axioms Kasumi.Buried.Moment.Higher.Transfer.even
#print axioms Kasumi.Buried.Moment.Higher.Transfer.u_step
#print axioms Kasumi.Buried.Moment.Higher.Transfer.h_step
#print axioms Kasumi.Buried.Moment.Higher.Transfer.registers
