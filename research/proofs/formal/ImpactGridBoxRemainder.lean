import ImpactGridBoxExponential

/-!
A putative integral linear relation would give an integer of norm strictly
between zero and one. The prime and factorial estimate are used only in
this proof and do not enter the numerical evaluator.
-/
namespace Kasumi.Impact.Port.GridBox
open Polynomial Filter
open scoped BigOperators

noncomputable section

def remainder (p : ℕ) (N : ℤ) (g : ℤ[X]) (i : ℕ) : ℂ :=
  (N:ℂ)*Complex.exp (clockRoot i) - (p:ℂ)*(g.eval (clockRoot i):ℤ)

def integerSamples (n : ℕ) (z : ℕ → ℤ) (g : ℤ[X]) : ℤ :=
  ∑ i ∈ Finset.range n, z i * g.eval (clockRoot i)

theorem remainder_sum {A : ℤ} {n : ℕ} {z : ℕ → ℤ}
    (hs : ∑ i ∈ Finset.range n, (z i:ℂ)*Complex.exp (clockRoot i) = -(A:ℂ))
    (p : ℕ) (N : ℤ) (g : ℤ[X]) :
    ∑ i ∈ Finset.range n, (z i:ℂ)*remainder p N g i =
      -((↑(A*N+(p:ℤ)*integerSamples n z g)):ℂ) := by
  have he : ∑ i ∈ Finset.range n, (z i:ℂ)*remainder p N g i =
      (N:ℂ)*(∑ i ∈ Finset.range n, (z i:ℂ)*Complex.exp (clockRoot i)) -
      (p:ℂ)*(↑(integerSamples n z g):ℂ) := by
    rw [integerSamples,Int.cast_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [remainder,Int.cast_mul]
    ring
  rw [he,hs]
  push_cast
  ring

theorem exponential_independence (n : ℕ) (z : ℕ → ℤ) {A : ℤ} (ha : A ≠ 0) :
    ∑ i ∈ Finset.range n, (z i:ℂ)*Complex.exp (clockRoot i) ≠ -(A:ℂ) := by
  intro hs
  let f := clockPolynomial n
  obtain ⟨c,hc⟩ := LindemannWeierstrass.exp_polynomial_approx f (clockPolynomial_nonzero n)
  let w := ∑ i ∈ Finset.range n, ‖(z i:ℂ)‖
  obtain ⟨p,hl,hp,hsml⟩ := large_prime (max (f.eval 0).natAbs A.natAbs) w c
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  obtain ⟨N,hn,g,_,hg⟩ := hc p h₁ hp
  have hb (i) (hi : i ∈ Finset.range n) :
      ‖remainder p N g i‖ ≤ c^p/((p-1).factorial:ℝ) := by
    have h := hg (clockPolynomial_root hi)
    rw [zsmul_eq_mul,nsmul_eq_mul,integer_evaluation] at h
    exact h
  have h₃ : 1 ≤ ‖∑ i ∈ Finset.range n, (z i:ℂ)*remainder p N g i‖ := by
    rw [remainder_sum hs,norm_neg]
    exact integer_norm (separate_integer hp ha h₂ hn _)
  apply not_le_of_gt hsml
  refine h₃.trans ((norm_sum_le _ _).trans ?_)
  unfold w
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb i hi) (norm_nonneg _)

end

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.remainder_sum
#print axioms Kasumi.Impact.Port.GridBox.exponential_independence
