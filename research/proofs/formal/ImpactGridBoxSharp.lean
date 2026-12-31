import ImpactGridBoxBarrier

/-!
The rescaling is fixed before optimization. The first time panel forces any common
coefficient to be at most one half. The statement also holds for each separate sweep
count.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

variable {h : ℝ} {j : ℕ}

theorem implicit_envelope (hh : 0 < h) (j : ℕ) :
    net h 1 j ≤ h*(1+2*h)/(2*(1+h)) := by
  have ht : (1/(1+h))^2 ≤ Q h j := by
    rw [Q,fractional hh]
    exact pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (pow_nonneg (Relax.fraction_bounds hh).1.le _)) _
  have he : 0 < Real.exp (2*h)-1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity))
  have hp : 0 < h*(3+2*h)/(2*(1+h)^2) := by positivity
  have hs : (1-(1/(1+h))^2)*Real.exp (2*h)-2*h - h*(1+2*h)/(2*(1+h))*(Real.exp (2*h)-1) =
      h*(3+2*h)/(2*(1+h)^2)*((1-h)*Real.exp (2*h)-(1+h)) := by
    field_simp
    ring
  apply (mul_le_mul_iff_of_pos_right he).mp
  rw [first_eq hh]
  refine le_trans (sub_le_sub
    (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) (Real.exp_pos _).le) le_rfl) ?_
  rw [←sub_nonpos,hs]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (rational_exp hh))

theorem sharp_each (hj : 2 ≤ j) (B : ℝ) :
    (∀ h : ℝ, 0 < h → ∀ n : ℕ, 0 < n → B*h/(1+h)^2 ≤ net h n j) ↔ B ≤ 1/2 := by
  constructor
  · intro hB
    by_contra! he
    let v := min 1 ((B-1/2)/4)
    have hv : 0 < v := lt_min one_pos (div_pos (sub_pos.mpr he) (by norm_num))
    have hu : v ≤ 1 := min_le_left _ _
    have hk : v ≤ (B-1/2)/4 := min_le_right _ _
    have hl := (hB v hv 1 Nat.one_pos).trans (implicit_envelope hv j)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hl
    have hb : B ≤ (1+2*v)*(1+v)/2 := by
      apply (mul_le_mul_iff_of_pos_right
        (by positivity : 0 < v*(2*(1+v)))).mp
      linarith only [hl]
    linarith only [hb,hk,mul_le_of_le_one_right hv.le hu,hv]
  intro hB h hh n hn
  refine le_trans ?_ (all_steps hh hn hj)
  rw [margin,←div_div]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hB hh.le]

theorem sharp_global : IsGreatest
    {B : ℝ | ∀ h : ℝ, 0 < h → ∀ n j : ℕ, 0 < n → 2 ≤ j → B*h/(1+h)^2 ≤ net h n j}
    (1/2) :=
  ⟨fun h hh n _ hn hj => (sharp_each hj (1/2)).mpr le_rfl h hh n hn,
    fun B hB => (sharp_each (le_rfl : 2 ≤ 2) B).mp
      (fun h hh n hn => hB h hh n 2 hn le_rfl)⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.implicit_envelope
#print axioms Kasumi.Impact.Port.GridBox.sharp_each
#print axioms Kasumi.Impact.Port.GridBox.sharp_global
