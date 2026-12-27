import SimplexShape

/-! Normalized one-dimensional rules for the collapsed-coordinate map.
k=1 means uniform measure and k=2 means density 2(1-t). Exactness for
ordinary powers implies exactness for all mixed powers below. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def betaMoment (k a b : ℕ) : ℝ :=
  k * fact a * fact (k-1+b) / fact (k+a+b)

structure Segment (α : Type) [Fintype α] (k n : ℕ) where
  t : α → ℝ
  w : α → ℝ
  inside : ∀ i, 0 ≤ t i ∧ t i ≤ 1
  moments : ∀ a, a ≤ n → ∑ i, w i * t i ^ a = betaMoment k a 0

variable {k n a b : ℕ} {α : Type} [Fintype α]

theorem beta_zero (hk : k ≠ 0) (a : ℕ) :
    betaMoment k a 0 = fact k * fact a / fact (k+a) := by
  simp only [betaMoment,add_zero]
  rw [← fact_down k hk]
  ring

theorem beta_step (hk : k ≠ 0) (a b : ℕ) :
    betaMoment k a b - betaMoment k (a+1) b = betaMoment k a (b+1) := by
  have hd : (k : ℝ) + a + b + 1 ≠ 0 := by positivity
  unfold betaMoment
  rw [show k+(a+1)+b = k+a+b+1 by omega,show k+a+(b+1) = k+a+b+1 by omega,
    show k-1+(b+1) = k-1+b+1 by omega,fact_succ (k+a+b),fact_succ (k-1+b),fact_succ a]
  simp only [Nat.cast_add]
  field_simp [fact_nonzero]
  ring

theorem segment_powers (R : Segment α k n) (hk : k ≠ 0) (h : a+b ≤ n) :
    ∑ i, R.w i * (R.t i ^ a * (1-R.t i) ^ b) = betaMoment k a b := by
  induction b generalizing a with
  | zero => simpa only [pow_zero,mul_one] using R.moments a (by omega)
  | succ b ih =>
    rw [← beta_step hk,← ih (a := a) (by omega),← ih (a := a+1) (by omega),← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [pow_succ,pow_succ]; ring

theorem beta_one (a b : ℕ) :
    betaMoment 1 a b = fact a * fact b / fact (1+a+b) := by
  simp [betaMoment]

theorem beta_two (a b c : ℕ) :
    betaMoment 2 a (b+c) * betaMoment 1 b c =
      fact 2 * fact a * fact b * fact c / fact (2+a+b+c) := by
  rw [beta_one,betaMoment]
  rw [show 2-1+(b+c) = 1+b+c by omega,show 2+a+(b+c) = 2+a+b+c by omega]
  have he : fact 2 = 2 := by norm_num [fact,Nat.factorial]
  rw [he]
  push_cast
  field_simp [fact_nonzero]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.beta_zero
#print axioms Kasumi.Simplex.beta_step
#print axioms Kasumi.Simplex.segment_powers
#print axioms Kasumi.Simplex.beta_one
#print axioms Kasumi.Simplex.beta_two
