import LargeLowerTrig
import LargeLowerCompare

/-! Four frequency bands, each with one common attenuation certificate. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Phase
open Real
variable {x : ℝ} {j : ℕ}

def band (j : ℕ) : ℕ :=
  if j=1 then 1 else if j≤3 then 2 else if j≤5 then 3 else 4

def radius (a : ℕ) := if a=2 then 20 else if a=3 then 14 else 9

def trim (a : ℕ) (x : ℝ) :=
  if a=0 then x
  else if a=1 then (if |x|≤1/2 then x/2 else if |x|≤3/4 then 3*x/4 else x)
  else if 40*|x| ≤ radius a then 0 else x

theorem trim_neg (a : ℕ) (x : ℝ) : trim a (-x) = -trim a x := by
  unfold trim
  rw [abs_neg]
  split_ifs <;> ring

theorem trim_zero (a : ℕ) : trim a 0 = 0 := by
  unfold trim
  split_ifs <;> ring

theorem trim_same (x : ℝ) : trim 0 x = x := if_pos rfl

theorem band_range (j : ℕ) : 1 ≤ band j ∧ band j ≤ 4 := by
  unfold band
  split_ifs <;> omega

theorem small (hj : 1 ≤ j) (hj' : j ≤ 8) (hx : 0 ≤ x) :
    sinh x^2 - sin (j*x)^2 ≤ sinh (trim (band j) x)^2 := by
  have hb := band_range j
  rw [trim,if_neg (by omega : band j ≠ 0),abs_of_nonneg hx]
  by_cases he : j=1
  · subst j
    rw [if_pos (by decide : band 1 = 1),Nat.cast_one,one_mul]
    split
    · exact first_half hx ‹_›
    split
    · exact first_mid hx ‹_›
    exact sub_le_self _ (sq_nonneg _)
  have h1 : band j ≠ 1 := by unfold band; split_ifs <;> omega
  rw [if_neg h1]
  split
  · rename_i hr
    have h2 : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    have h3 : (j:ℝ)=2 ∨ 3 ≤ (j:ℝ) := by
      exact_mod_cast (show j=2 ∨ 3 ≤ j by omega)
    have hh : x ≤ 1/2 := by
      unfold radius at hr
      split_ifs at hr <;> norm_num at hr <;> linarith
    refine stronger hx hh h2 h3 ?_
    by_cases h4 : j ≤ 3
    · have h5 : (j:ℝ) ≤ 3 := by exact_mod_cast h4
      linarith only [mul_le_mul_of_nonneg_right h5 hx,hh]
    by_cases h5 : j ≤ 5
    · have h6 : (j:ℝ) ≤ 5 := by exact_mod_cast h5
      simp [radius,band,he,h4,h5] at hr
      linarith only [mul_le_mul_of_nonneg_right h6 hx,hr]
    have h6 : (j:ℝ) ≤ 8 := by exact_mod_cast hj'
    simp [radius,band,he,h4,h5] at hr
    linarith only [mul_le_mul_of_nonneg_right h6 hx,hr]
  exact sub_le_self _ (sq_nonneg _)

theorem damp (hj : 1 ≤ j) (hj' : j ≤ 8) (x : ℝ) :
    ‖factor (mix x (j*x))‖ ≤ exp (trim (band j) x) + exp (-trim (band j) x) := by
  apply contraction
  rcases le_total 0 x with h|h
  · exact small hj hj' h
  simpa only [trim_neg,mul_neg,sinh_neg,sin_neg,neg_sq] using small hj hj' (neg_nonneg.mpr h)

end Phase

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Phase.damp
