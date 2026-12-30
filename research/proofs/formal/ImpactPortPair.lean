import ImpactPortMonotone

/-! Two sweeps are sufficient at every positive step and every positive horizon. The positivity margin follows from a quadratic exponential minorant. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

open Relax (factor fraction)

theorem more (hh : 0 < h) (hn : 0 < n) (hj : j < m) : net h n j < net h n m := by
  obtain ⟨hf,hl,_⟩ := Relax.fraction_bounds hh
  have hc : Q h m < Q h j := by
    rw [Q,Q,fractional hh,fractional hh]
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    exact add_lt_add_left (pow_lt_pow_right_of_lt_one₀ hf hl (Nat.succ_lt_succ hj)) _
  have p := pressure hh
  rw [net_eq,net_eq]
  exact sub_lt_sub_right (div_lt_div_of_pos_right (sub_lt_sub_left
    (pow_lt_pow_left₀ hc (p.1.trans (momentum_order hh m)).le hn.ne') _)
    (sub_pos.mpr (pow_lt_one₀ p.1.le p.2 hn.ne'))) _

theorem first_factor (hh : 0 < h) (j : ℕ) :
    0 < net h 1 j ↔ 2*h < (1-Q h j)*Real.exp (2*h) := by
  have he : 0 < Real.exp (2*h)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [←mul_pos_iff_of_pos_right he,first_eq hh j,sub_pos]

theorem quadratic_exp (hh : 0 < h) : 1+2*h+2*h^2 ≤ Real.exp (2*h) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2*h) 3)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  linarith only []

theorem pair_margin (hh : 0 < h) :
    (1-Q h 2)*(1+2*h+2*h^2)-2*h =
      h^2*(1+6*h+16*h^2+22*h^3+16*h^4+6*h^5)/(1+h)^6 := by
  rw [Q,fractional hh,fraction]
  field_simp
  ring

theorem pair_positive (hh : 0 < h) : 0 < net h 1 2 := by
  apply (first_factor hh 2).mpr
  refine lt_of_lt_of_le (b:=(1-Q h 2)*(1+2*h+2*h^2)) ?_
    (mul_le_mul_of_nonneg_left (quadratic_exp hh) (sub_nonneg.mpr
      (retained_lag hh (by decide : 0 < 2)).le))
  rw [←sub_pos,pair_margin hh]
  positivity

theorem two_suffice (hh : 0 < h) (hn : 0 < n) (hj : 2 ≤ j) : 0 < net h n j := by
  have h₁ : 0 < net h 1 j := by
    rcases hj.eq_or_lt with rfl | ht
    · exact pair_positive hh
    exact (pair_positive hh).trans (more hh Nat.one_pos ht)
  rcases (show 1 ≤ n from hn).eq_or_lt with rfl | ht
  · exact h₁
  exact h₁.trans (net_mono hh (by omega) Nat.one_pos ht)

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.more
#print axioms Kasumi.Impact.Port.first_factor
#print axioms Kasumi.Impact.Port.quadratic_exp
#print axioms Kasumi.Impact.Port.pair_margin
#print axioms Kasumi.Impact.Port.pair_positive
#print axioms Kasumi.Impact.Port.two_suffice
