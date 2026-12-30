import ImpactGridBoxSharp

/-!
The optimal constant changes sign for a single sweep. Explicit polynomial
remainders bound its small-step limit on both sides without a series
assumption or a reference solution.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

variable {h : ℝ} {n : ℕ}

theorem single_reserve (hh : 0 < h) :
    (1-Q h 1)*(1+2*h+2*h^2) - 2*h + margin h*(2*h+2*h^2) =
      h^3*(3+5*h+3*h^2)/(1+h)^4 := by
  rw [margin,Q,fractional hh,Relax.fraction]
  field_simp
  ring

theorem single_first (hh : 0 < h) : -margin h < net h 1 1 := by
  have he : 0 < Real.exp (2*h)-1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity))
  have hz : 0 < 1-Q h 1+margin h := add_pos
    (sub_pos.mpr (retained_lag hh Nat.one_pos)) (by unfold margin; positivity)
  have hm : 0 < h^3*(3+5*h+3*h^2)/(1+h)^4 := by positivity
  apply (mul_lt_mul_iff_of_pos_right he).mp
  rw [first_eq hh]
  linarith only [single_reserve hh,hm,mul_le_mul_of_nonneg_left (quadratic_exp hh) hz.le]

theorem single_lower (hh : 0 < h) (hn : 0 < n) : -margin h < net h n 1 := by
  rcases (show 1 ≤ n from hn).eq_or_lt with rfl|ht
  · exact single_first hh
  exact (single_first hh).trans (net_mono hh Nat.one_pos Nat.one_pos ht)

theorem single_upper (hh : 0 < h) :
    net h 1 1 ≤ h*(-1+2*h+4*h^2+2*h^3)/(2*(1+h)^3) := by
  have h₀ : 1-2*h ≤ P h := by
    rw [P]
    linarith only [Real.add_one_le_exp (-(2*h))]
  have hz : 0 ≤ (2*h-(1-Q h 1))/(2*h) :=
    div_nonneg (by linarith only [h₀,momentum_order hh 1]) (by positivity)
  have he : 0 < Real.exp (2*h)-1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity))
  have heq : (1-Q h 1)*Real.exp (2*h)-2*h -
      h*(-1+2*h+4*h^2+2*h^3)/(2*(1+h)^3)*(Real.exp (2*h)-1) =
      (2*h-(1-Q h 1))/(2*h)*((1-h)*Real.exp (2*h)-(1+h)) := by
    rw [Q,fractional hh,Relax.fraction]
    field_simp
    ring
  apply (mul_le_mul_iff_of_pos_right he).mp
  rw [first_eq hh,←sub_nonpos,heq]
  exact mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr (rational_exp hh))

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.single_reserve
#print axioms Kasumi.Impact.Port.GridBox.single_first
#print axioms Kasumi.Impact.Port.GridBox.single_lower
#print axioms Kasumi.Impact.Port.GridBox.single_upper
