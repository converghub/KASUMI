import SimplexClip

/-! Exact mean of the positive part of an affine function on a triangle.
The divided differences also give formulas when two vertex values agree.
The outer integral uses x and then the row y in [0,1-x]. -/
noncomputable section
namespace Kasumi.Simplex
open intervalIntegral

def ramp (a b c x y : ℝ) := (c-a)*y + mixLine a b x

def clipArea (a b c : ℝ) :=
  if a = c then
    if a = b then max 0 a else 2*(b*clipMean 1 a b - clipMean 2 a b)/(b-a)
  else (clipMean 2 c b - clipMean 2 a b)/(c-a)

def clipRow (a b c x : ℝ) := ∫ y in (0:ℝ)..(1-x), max 0 (ramp a b c x y)

theorem row_nondegenerate {a c : ℝ} (h : a ≠ c) (b x : ℝ) :
    clipRow a b c x =
      (clipPower 2 (mixLine c b x) - clipPower 2 (mixLine a b x)) / (2*(c-a)) := by
  have he := clip_linear (n := 1) one_ne_zero (sub_ne_zero.mpr h.symm) (mixLine a b x) (1-x)
  rw [show (c-a)*(1-x)+mixLine a b x = mixLine c b x by unfold mixLine; ring] at he
  simpa only [clipRow,ramp,clipPower,pow_one,Nat.cast_one,one_add_one_eq_two] using he

theorem row_parallel (a b x : ℝ) :
    clipRow a b a x = (1-x) * max 0 (mixLine a b x) := by
  simp [clipRow,ramp,integral_const,smul_eq_mul]

theorem parallel_identity {a b : ℝ} (h : a ≠ b) (x : ℝ) :
    (1-x) * max 0 (mixLine a b x) =
      (b * clipPower 1 (mixLine a b x) - clipPower 2 (mixLine a b x)) / (b-a) := by
  rw [← clip_power_identity,clipPower,pow_one]
  apply (eq_div_iff (sub_ne_zero.mpr h.symm)).mpr
  unfold mixLine
  ring

theorem area_constant (a : ℝ) : 2*(∫ x in (0:ℝ)..1, clipRow a a a x) = max 0 a := by
  have he (x : ℝ) : clipRow a a a x = (1-x)*max 0 a := by simp [row_parallel,mixLine]
  simp only [he,integral_mul_const]
  have hi : (∫ x in (0:ℝ)..1, 1-x) = 1/2 := by
    rw [integral_sub (f := fun _ => (1:ℝ)) (g := fun t => t) (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _),integral_const,smul_eq_mul]
    have ht := integrate_power 1 1
    norm_num at ht ⊢
    linarith
  rw [hi]
  ring

theorem area_parallel {a b : ℝ} (h : a ≠ b) :
    2*(∫ x in (0:ℝ)..1, clipRow a b a x) = 2*(b*clipMean 1 a b - clipMean 2 a b)/(b-a) := by
  simp only [row_parallel,parallel_identity h,integral_div]
  rw [integral_sub ((continuous_const.mul (clip_line_cont 1 a b)).intervalIntegrable _ _)
    ((clip_line_cont 2 a b).intervalIntegrable _ _),integral_const_mul,
    clip_mean one_ne_zero,clip_mean (by decide : 2 ≠ 0)]
  ring

theorem area_distinct {a c : ℝ} (h : a ≠ c) (b : ℝ) :
    2*(∫ x in (0:ℝ)..1, clipRow a b c x) = (clipMean 2 c b - clipMean 2 a b)/(c-a) := by
  simp only [row_nondegenerate h,integral_div]
  rw [integral_sub ((clip_line_cont 2 c b).intervalIntegrable _ _)
    ((clip_line_cont 2 a b).intervalIntegrable _ _),clip_mean (by decide : 2 ≠ 0),
    clip_mean (by decide : 2 ≠ 0)]
  field_simp [sub_ne_zero.mpr h.symm]
  ring

theorem clip_area (a b c : ℝ) :
    2*(∫ x in (0:ℝ)..1, clipRow a b c x) = clipArea a b c := by
  rw [clipArea]
  split
  · next hc =>
    subst c
    split
    · next hb => subst b; exact area_constant _
    · next hb => exact area_parallel hb
  · next hc => exact area_distinct hc _

end Kasumi.Simplex

#print axioms Kasumi.Simplex.row_nondegenerate
#print axioms Kasumi.Simplex.row_parallel
#print axioms Kasumi.Simplex.parallel_identity
#print axioms Kasumi.Simplex.area_constant
#print axioms Kasumi.Simplex.area_parallel
#print axioms Kasumi.Simplex.area_distinct
#print axioms Kasumi.Simplex.clip_area
