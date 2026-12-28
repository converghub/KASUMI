import ExtraLowerClip
import Mathlib.Data.Real.Pi.Bounds

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Slow
open Large.Phase
variable {x u r : ℝ} {j : ℕ}


def pitch (j : ℕ) : ℝ := j*(3/5:ℝ)
def group (j : ℕ) := if j ≤ 3 then 1 else if j ≤ 6 then 2 else 3
def shrink (j : ℕ) (x : ℝ) := if j=1 then slice x else trim (group j) x

theorem shrink_neg (j : ℕ) (x : ℝ) : shrink j (-x) = -shrink j x := by
  unfold shrink
  split <;> simp [trim_neg,slice_neg]

theorem shrink_zero (j : ℕ) : shrink j 0 = 0 := by
  unfold shrink
  split <;> simp [trim_zero,slice_zero]

theorem first (hx : 0 ≤ x) (hr : 1 ≤ r) (ht : r ≤ 9/5) :
    sinh x^2 - sin (r*x)^2 ≤ sinh (trim 1 x)^2 := by
  by_cases hu : x ≤ 3/4
  · have hv := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [pi_pos,hx] : -(π/2) ≤ x)
      (by linarith only [pi_gt_three,hu,mul_le_mul_of_nonneg_right ht hx] : r*x ≤ π/2)
      (by linarith only [mul_le_mul_of_nonneg_right hr hx])
    have hs := pow_le_pow_left₀
      (sin_nonneg_of_nonneg_of_le_pi hx (by linarith only [pi_gt_three,hu])) hv 2
    have hp := Phase.small (by decide : 1 ≤ 1) (by decide) hx
    norm_num [Phase.band] at hp
    linarith only [hs,hp]
  rw [trim,if_neg (by decide : 1≠0),if_pos rfl,abs_of_nonneg hx,if_neg (by linarith),if_neg hu]
  exact sub_le_self _ (sq_nonneg _)

theorem second (hx : 0 ≤ x) (hu : x ≤ 1/2) (hr : 12/5 ≤ r) (ht : r*x ≤ 9/5) :
    sinh x^2 - sin (r*x)^2 ≤ sinh 0^2 := by
  have hh := sinh_local hx (by linarith only [hu])
  have h2 := pow_le_pow_left₀ hx hu 2
  have h3 := pow_le_pow_left₀ hx hu 3
  have hb : sinh x ≤ 21/20*x := hh.2.trans (by
    linarith only [mul_le_mul_of_nonneg_left h2 hx,mul_le_mul_of_nonneg_left h3 hx,hx])
  have ha : sinh x ≤ sin (r*x) := by
    refine hb.trans (le_trans ?_ (sin_wide (mul_nonneg (by linarith only [hr]) hx) ht))
    linarith only [mul_le_mul_of_nonneg_right hr hx,hx]
  exact (sub_nonpos.mpr (pow_le_pow_left₀ (hx.trans hh.1) ha 2)).trans (sq_nonneg _)

theorem attenuation (hj : 1 ≤ j) (hk : j ≤ 8) (hx : 0 ≤ x) :
    sinh x^2 - sin (pitch j*x)^2 ≤ sinh (shrink j x)^2 := by
  by_cases he : j=1
  · subst j
    simpa [shrink,pitch] using small hx
  rw [shrink,if_neg he]
  by_cases hl : j ≤ 3
  · rw [group,if_pos hl]
    have h1 : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    have h2 : (j:ℝ) ≤ 3 := by exact_mod_cast hl
    apply first hx <;> unfold pitch <;> linarith only [h1,h2]
  have h1 : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have h2 : (j:ℝ) ≤ 8 := by exact_mod_cast hk
  have h3 : 12/5 ≤ pitch j := by unfold pitch; linarith only [h1]
  by_cases h4 : j ≤ 6
  · have h5 : (j:ℝ) ≤ 6 := by exact_mod_cast h4
    have hu : pitch j ≤ 18/5 := by unfold pitch; linarith only [h5]
    rw [group,if_neg hl,if_pos h4,trim,if_neg (by decide : 2≠0),if_neg (by decide : 2≠1),abs_of_nonneg hx]
    rw [show (Phase.radius 2 : ℝ) = 20 by norm_num [Phase.radius]]
    split
    · apply second hx (by linarith) h3
      linarith [mul_le_mul_of_nonneg_right hu hx]
    exact sub_le_self _ (sq_nonneg _)
  have hu : pitch j ≤ 24/5 := by unfold pitch; linarith only [h2]
  rw [group,if_neg hl,if_neg h4,trim,if_neg (by decide : 3≠0),if_neg (by decide : 3≠1),abs_of_nonneg hx]
  rw [show (Phase.radius 3 : ℝ) = 14 by norm_num [Phase.radius]]
  split
  · apply second hx (by linarith) h3
    linarith [mul_le_mul_of_nonneg_right hu hx]
  exact sub_le_self _ (sq_nonneg _)

theorem damp (hj : 1 ≤ j) (hk : j ≤ 8) (x : ℝ) :
    ‖factor (mix x (pitch j*x))‖ ≤ exp (shrink j x) + exp (-shrink j x) := by
  apply contraction
  rcases le_total 0 x with h|h
  · exact attenuation hj hk h
  simpa only [shrink_neg,mul_neg,sinh_neg,sin_neg,neg_sq] using
    attenuation hj hk (neg_nonneg.mpr h)

end Slow

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Slow.damp
