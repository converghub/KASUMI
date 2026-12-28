import Oracle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A product of two-point laws with prescribed mean.
    All expressions are finite sums, also at the deterministic endpoints. -/
noncomputable section
namespace Kasumi.Coin
variable {I : Type} [Fintype I] [DecidableEq I] {z : ℝ}

def bit (b : Bool) : ℝ := if b then 1 else -1

def mass (z : ℝ) (x : I → Bool) : ℝ := ∏ i, (1 + z * bit (x i))/2

def mean (z : ℝ) (f : (I → Bool) → ℝ) : ℝ := ∑ x, mass z x * f x

theorem weight_nonneg (hz : |z| ≤ 1) (b : Bool) : 0 ≤ (1 + z * bit b)/2 := by
  obtain ⟨hm,hp⟩ := abs_le.mp hz
  cases b <;> simp [bit] <;> linarith

omit [DecidableEq I] in
theorem mass_nonneg (hz : |z| ≤ 1) (x : I → Bool) : 0 ≤ mass z x :=
  Finset.prod_nonneg fun _ _ => weight_nonneg hz _

theorem weight_sum (z : ℝ) : (∑ b : Bool, (1 + z * bit b)/2) = 1 := by
  simp [bit]
  ring

theorem mass_sum (z : ℝ) : (∑ x : I → Bool, mass z x) = 1 := by
  have h := Fintype.prod_sum (ι := I) (κ := fun _ => Bool)
    (fun _ b => (1 + z * bit b)/2)
  unfold mass
  rw [← h]
  exact Finset.prod_eq_one fun _ _ => weight_sum z

theorem mean_const (z c : ℝ) : mean z (fun _ : I → Bool => c) = c := by
  rw [mean, ← Finset.sum_mul, mass_sum, one_mul]

theorem mean_prod (z : ℝ) (f : I → Bool → ℝ) :
    mean z (fun x => ∏ i, f i (x i)) =
    ∏ i, ∑ b, ((1 + z * bit b)/2) * f i b := by
  rw [Fintype.prod_sum]
  simp only [mean, mass, Finset.prod_mul_distrib]

end Kasumi.Coin

#print axioms Kasumi.Coin.mass_nonneg
#print axioms Kasumi.Coin.mass_sum
#print axioms Kasumi.Coin.mean_prod
