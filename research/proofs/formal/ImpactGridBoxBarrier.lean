import ImpactPortPair

/-!
After two or more sweeps, the net coefficient multiplied by (1+h)²/h is at least one
half. A quadratic lower bound on the exponential suffices for all panel counts.
Sharpness is proved in ImpactGridBoxSharp.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

variable {h : ℝ} {n j : ℕ}

noncomputable def margin (h : ℝ) := h/(2*(1+h)^2)

theorem first_reserve (hh : 0 < h) :
    h^2/(1+h) ≤ (1-Q h 2)*(1+2*h+2*h^2)-2*h := by
  rw [pair_margin hh]
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ (1+h) 5,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
  linarith only [hh,pow_pos hh 2,pow_pos hh 3,pow_pos hh 4,pow_pos hh 5]

theorem fraction_barrier {z A : ℝ} (hh : 0 < h)
    (hl : h^2/(1+h) ≤ z*(1+2*h+2*h^2)-2*h)
    (hz : z ≤ 2*h) (ha : 1+2*h+2*h^2 ≤ A) :
    margin h * (A-1) ≤ z*A - 2*h := by
  have hk : 0 < 2*h+2*h^2 := by positivity
  have he : margin h * (2*h+2*h^2) = h^2/(1+h) := by
    unfold margin
    field_simp
    ring
  rw [←he] at hl
  have hm : margin h ≤ z := by
    apply (mul_le_mul_iff_of_pos_right hk).mp
    linarith only [hl,hz]
  linarith only [hl,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hm)]

theorem first_bound (hh : 0 < h) : margin h ≤ net h 1 2 := by
  have h₀ : 1-2*h ≤ P h := by
    rw [P]
    linarith only [Real.add_one_le_exp (-(2*h))]
  have hw : 1-Q h 2 ≤ 2*h := by linarith only [h₀,momentum_order hh 2]
  have he : 0 < Real.exp (2*h)-1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity))
  apply (mul_le_mul_iff_of_pos_right he).mp
  rw [first_eq hh]
  exact fraction_barrier hh (first_reserve hh) hw (quadratic_exp hh)

theorem all_steps (hh : 0 < h) (hn : 0 < n) (hj : 2 ≤ j) :
    margin h ≤ net h n j := by
  have hu : net h 1 2 ≤ net h 1 j := by
    rcases hj.eq_or_lt with rfl|ht
    · exact le_rfl
    exact (more hh Nat.one_pos ht).le
  refine (first_bound hh).trans (hu.trans ?_)
  rcases (show 1 ≤ n from hn).eq_or_lt with rfl|ht
  · exact le_rfl
  exact (net_mono hh (by omega) Nat.one_pos ht).le

theorem speed_margin (hh : 0 < h) (hn : 0 < n) : margin h ≤ speed h n := by
  have hx := all_steps hh hn (le_rfl : 2 ≤ 2)
  rw [net] at hx
  linarith only [hx,(damping_bounds hh hn 2).2]

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.first_reserve
#print axioms Kasumi.Impact.Port.GridBox.fraction_barrier
#print axioms Kasumi.Impact.Port.GridBox.first_bound
#print axioms Kasumi.Impact.Port.GridBox.all_steps
#print axioms Kasumi.Impact.Port.GridBox.speed_margin
