import SimplexPositive

/-! A general existence argument for quadrature weights on distinct
abscissae, via the transpose of a univariate Vandermonde matrix. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {n : ℕ} {t w : Fin n → ℝ}

def powersMap (t : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w a := ∑ i, w i * t i ^ a.val
  map_add' w v := by funext a; simp [add_mul,sum_add_distrib]
  map_smul' z w := by funext a; simp [mul_assoc,mul_sum]

theorem zero_on_factors (h : powersMap t w = 0) (S : Finset (Fin n))
    (a : ℕ) (ha : a + S.card < n) :
    ∑ i, w i * t i ^ a * ∏ j ∈ S, (t i-t j) = 0 := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    have he := congrFun h ⟨a,by omega⟩
    simpa [powersMap] using he
  | @insert j S hj ih =>
    rw [card_insert_of_not_mem hj] at ha
    have h₁ := ih (a+1) (by omega)
    have h₂ := ih a (by omega)
    calc
      _ = (∑ i, w i * t i ^ (a+1) * ∏ l ∈ S, (t i-t l)) -
          (∑ i, w i * t i ^ a * ∏ l ∈ S, (t i-t l)) * t j := by
        rw [sum_mul,← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [prod_insert hj,pow_succ]
        ring
      _ = 0 := by rw [h₁,h₂,zero_mul,sub_zero]

theorem moment_kernel (ht : Function.Injective t) (h : powersMap t w = 0) : w = 0 := by
  funext i
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have he := zero_on_factors h (univ.erase i) 0 (by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
  rw [sum_eq_single i] at he
  · have hp : ∏ j ∈ univ.erase i, (t i-t j) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (ht.ne (mem_erase.mp hj).1.symm)
    simpa using (mul_eq_zero.mp he).resolve_right hp
  · intro j _ hj
    have hz : ∏ l ∈ univ.erase i, (t j-t l) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) (sub_self _)
    rw [hz,mul_zero]
  · simp

theorem moments_bijective (ht : Function.Injective t) : Function.Bijective (powersMap t) := by
  have hi : Function.Injective (powersMap t) := by
    intro u v he
    exact sub_eq_zero.mp (moment_kernel ht (by rw [map_sub,he,sub_self]))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem moment_fit (ht : Function.Injective t) (m : ℕ → ℝ) :
    ∃ w : Fin n → ℝ, ∀ a, a < n → ∑ i, w i * t i ^ a = m a := by
  obtain ⟨w,h⟩ := (moments_bijective ht).2 (fun a => m a.val)
  exact ⟨w,fun a ha => congrFun h ⟨a,ha⟩⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.zero_on_factors
#print axioms Kasumi.Simplex.moment_kernel
#print axioms Kasumi.Simplex.moments_bijective
#print axioms Kasumi.Simplex.moment_fit
