import SimplexClipArea

/-! Sorting the affine vertex values does not affect the clipped mean.
The repeated-value case uses x(x₊)²=(x₊)³. -/
noncomputable section
namespace Kasumi.Simplex

theorem reverse_clip (n : ℕ) (a b : ℝ) : clipMean n a b = clipMean n b a := by
  by_cases h : a = b
  · rw [h]
  rw [clipMean,clipMean,if_neg h,if_neg (Ne.symm h),
    show clipPower (n+1) a - clipPower (n+1) b = -(clipPower (n+1) b - clipPower (n+1) a)
      by ring,show a - b = -(b - a) by ring,mul_neg,neg_div_neg_eq]

theorem opposite_clip (a b c : ℝ) : clipArea a b c = clipArea c b a := by
  by_cases h : a = c
  · rw [h]
  rw [clipArea,clipArea,if_neg h,if_neg (Ne.symm h),
    show clipMean 2 a b - clipMean 2 c b = -(clipMean 2 c b - clipMean 2 a b)
      by ring,show a - c = -(c - a) by ring,neg_div_neg_eq]

theorem clip_cube (a : ℝ) : a * clipPower 2 a = clipPower 3 a := by
  unfold clipPower
  rcases le_total 0 a with h|h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

theorem repeated_clip (a b : ℝ) : clipArea a b a = clipArea b a a := by
  by_cases h : a = b
  · rw [h]
  rw [clipArea,clipArea,if_pos rfl,if_neg h,if_neg (Ne.symm h),
    reverse_clip 2 b a,clipMean,clipMean,clipMean]
  simp only [if_pos rfl,if_neg h]
  have hab := sub_ne_zero.mpr (Ne.symm h)
  have hba := sub_ne_zero.mpr (show a ≠ b from h)
  norm_num
  field_simp
  rw [← clip_cube a,← clip_cube b]
  ring

theorem distinct_clip {a b c : ℝ} (ha : a ≠ c) (hb : b ≠ c) (hc : a ≠ b) :
    clipArea a b c = clipArea b a c := by
  rw [clipArea,clipArea,if_neg ha,if_neg hb,reverse_clip 2 b a]
  have h₁ := sub_ne_zero.mpr ha
  have h₂ := sub_ne_zero.mpr hb
  have h₃ := sub_ne_zero.mpr hc.symm
  have h₄ := sub_ne_zero.mpr ha.symm
  have h₅ := sub_ne_zero.mpr hb.symm
  norm_num [clipMean,hc,Ne.symm ha,Ne.symm hb]
  field_simp
  ring

theorem exchange_clip (a b c : ℝ) : clipArea a b c = clipArea b a c := by
  by_cases ha : a = c
  · subst c; exact repeated_clip _ _
  by_cases hb : b = c
  · subst c; exact (repeated_clip _ _).symm
  by_cases hc : a = b
  · rw [hc]
  exact distinct_clip ha hb hc

end Kasumi.Simplex

#print axioms Kasumi.Simplex.reverse_clip
#print axioms Kasumi.Simplex.opposite_clip
#print axioms Kasumi.Simplex.clip_cube
#print axioms Kasumi.Simplex.repeated_clip
#print axioms Kasumi.Simplex.distinct_clip
#print axioms Kasumi.Simplex.exchange_clip
