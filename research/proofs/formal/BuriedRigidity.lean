import BuriedEigen

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial
variable {N : ℕ} {xs ys : List ℝ} {R : Finset ℝ} {l u : ℝ}
variable {vs ws : List ℝ} {U : Finset ℝ} (h : Tight N l u xs ys R) (e : Tight N l u vs ws U)

theorem match_top {zs zs' : List ℝ} (hz : zs.length=N) (hw : zs'.length=N)
    {k : ℕ} (hk : N ≤ k) : (prodP zs).coeff k = (prodP zs').coeff k := by
  have h1 := (prod_degree zs).trans hz
  have h2 := (prod_degree zs').trans hw
  rcases hk.eq_or_lt with rfl|hl
  · have hp := (prod_monic zs).coeff_natDegree
    have hq := (prod_monic zs').coeff_natDegree
    rw [h1] at hp
    rw [h2] at hq
    exact hp.trans hq.symm
  rw [coeff_eq_zero_of_natDegree_lt (h1.trans_lt hl),
    coeff_eq_zero_of_natDegree_lt (h2.trans_lt hl)]

include h e
theorem equal_sum : prodP xs+prodP ys = prodP vs+prodP ws := by
  apply sub_eq_zero.mp
  apply nonresonant l u _ N
  · have hh := common_ode h
    have he := common_ode e
    unfold operator at hh he ⊢
    rw [map_sub,map_sub]
    linear_combination hh - he
  intro k hk
  rw [coeff_sub,coeff_add,coeff_add,match_top h.first e.first hk,
    match_top h.second e.second hk,sub_self]

theorem equal_product : prodP xs*prodP ys = prodP vs*prodP ws := by
  have he := congrArg derivative (equal_sum h e)
  rw [map_add,map_add,←equal_slopes h,←equal_slopes e] at he
  have hs : derivative (prodP xs) = derivative (prodP vs) := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ[X]) ≠ 0)
    rwa [two_mul,two_mul]
  have ht : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.size.ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.mpr ht))
  rw [←pell h,←pell e,hs]

theorem permuted : (prodP xs = prodP vs ∧ prodP ys = prodP ws) ∨
    (prodP xs = prodP ws ∧ prodP ys = prodP vs) := by
  have he := equal_sum h e
  have hf := equal_product h e
  have hp : (prodP xs - prodP vs)*(prodP xs-prodP ws) = 0 := by
    linear_combination prodP xs * he - hf
  rcases mul_eq_zero.mp hp with h1|h1
  · have h2 := sub_eq_zero.mp h1
    rw [h2] at he
    exact .inl ⟨h2,add_left_cancel he⟩
  have h2 := sub_eq_zero.mp h1
  rw [h2,add_comm (prodP vs)] at he
  exact .inr ⟨h2,add_left_cancel he⟩

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.match_top
#print axioms Kasumi.Buried.Extremal.equal_sum
#print axioms Kasumi.Buried.Extremal.equal_product
#print axioms Kasumi.Buried.Extremal.permuted
