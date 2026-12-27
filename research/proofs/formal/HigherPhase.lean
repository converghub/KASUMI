import HigherRoot

/-! The even and odd halves of one doubled real frequency grid are exactly the two pressure phases. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

open Complex (I)
open Real (pi)
variable {j i : ℕ} {z₀ : ℂ} {m : ℤ}

def wave (k : ℕ) (x : ℝ) := (2-2*Real.cos x)^k

theorem rotate (N j r : ℕ) :
    unity N ^ (2*j+r) = Complex.exp ((theta N (r*Real.pi) j:ℂ)*I) := by
  rw [unity,←Complex.exp_nat_mul,theta]
  apply congrArg Complex.exp
  push_cast
  ring

theorem response (N j r : ℕ) :
    2+node N (2*j+r)+(node N (2*j+r))⁻¹ =
      2-2*Complex.cos (theta N (r*Real.pi) j:ℂ) := by
  rw [node,rotate,inv_neg,←Complex.exp_neg,Complex.two_cos,neg_mul]
  ring

theorem split (f : ℕ → ℂ) (N : ℕ) :
    ∑ j∈Finset.range (2*N), f j =
    (∑ j∈Finset.range N, f (2*j))+(∑ j∈Finset.range N, f (2*j+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,Finset.sum_range_succ]
    ring

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.rotate
#print axioms Kasumi.Buried.Moment.Higher.response
#print axioms Kasumi.Buried.Moment.Higher.split
