import BuriedDecode

/-! Elementary symmetric functions of p+3 via their generating product. No multiset ordering or distinct-root assumptions. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def coeffs : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | p::xs, n+1 => coeffs xs (n+1)+(p+3)*coeffs xs n

def negatives (xs : List ℝ) (n : ℕ) := testSum xs (fun p => (-(p+3))^n)

def convolution (S C : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, S (n-i) * C i

variable (S : ℕ → ℝ) (p : ℝ) (xs : List ℝ) (n : ℕ)

theorem coefficient_zero : coeffs xs 0 = 1 := by cases xs <;> rfl

theorem convolve_cons :
    convolution S (coeffs (p::xs)) (n+1) =
      convolution S (coeffs xs) (n+1)+(p+3)*convolution S (coeffs xs) n := by
  unfold convolution
  rw [sum_range_succ',sum_range_succ' (n:=n) (f:=fun i => S (n+1-i)*coeffs xs i)]
  simp only [coeffs,Nat.succ_sub_succ_eq_sub,mul_add,sum_add_distrib,coefficient_zero]
  rw [mul_sum]
  have he : (∑ i ∈ range n, S (n-i) * ((p+3)*coeffs xs i)) =
      ∑ i ∈ range n, (p+3)*(S (n-i)*coeffs xs i) := by
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he]
  ring

theorem convolve_single :
    convolution (fun k => (-(p+3))^k) (coeffs (p::xs)) (n+1) =
      -(p+3)*coeffs xs n := by
  rw [convolve_cons]
  let u := -(p+3)
  have he : convolution (fun k => u^k) (coeffs xs) (n+1) =
      u*convolution (fun k => u^k) (coeffs xs) n+u*coeffs xs n := by
    unfold convolution
    rw [sum_range_succ,mul_sum]
    simp only [Nat.add_sub_cancel_left,pow_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [show n+1-i=n-i+1 by have := mem_range.mp hi; omega,pow_succ']
    ring
  dsimp only [u] at he
  rw [he]
  ring

theorem convolve_extend :
    convolution (negatives (p::xs)) (coeffs (p::xs)) (n+1) =
      convolution (negatives xs) (coeffs xs) (n+1) +
        (p+3)*convolution (negatives xs) (coeffs xs) n - (p+3)*coeffs xs n := by
  rw [←convolve_cons]
  have he (k : ℕ) : negatives (p::xs) k = (-(p+3))^k+negatives xs k := by
    simp [negatives,testSum]
  have hu := convolve_single p xs n
  unfold convolution at hu ⊢
  simp only [he,add_mul,sum_add_distrib]
  rw [hu]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.coefficient_zero
#print axioms Kasumi.Buried.convolve_cons
#print axioms Kasumi.Buried.convolve_single
#print axioms Kasumi.Buried.convolve_extend
