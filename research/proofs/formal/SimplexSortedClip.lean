import SimplexClipPermutation

/-! Positive means in the branch form used after sorting. The formulas
include zero-valued vertices, repeated extrema and a zero trace. -/
noncomputable section
namespace Kasumi.Simplex

def sortedLineMean (a b : ℝ) :=
  if b ≤ 0 then 0 else if 0 ≤ a then (a+b)/2 else b^2/(2*(b-a))

def sortedAreaMean (a b c : ℝ) :=
  if c ≤ 0 then 0 else if 0 ≤ a then (a+b+c)/3 else
  if b ≤ 0 then c^3 / (3*(c-a)*(c-b)) else
  ((a+b+c)*(b-a)*(c-a)-a^3) / (3*(b-a)*(c-a))

theorem clip_zero {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) {n : ℕ} (hn : n ≠ 0) :
    clipMean n a b = 0 := by
  simp [clipMean,clipPower,max_eq_left ha,max_eq_left hb,hn]

theorem linear_nonnegative {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    clipMean 1 a b = (a+b)/2 := by
  by_cases h : a = b
  · subst b; simp [clipMean,clipPower,max_eq_right ha]
  have h₁ := sub_ne_zero.mpr (Ne.symm h)
  norm_num [clipMean,h,clipPower,max_eq_right ha,max_eq_right hb]
  field_simp
  ring

theorem quadratic_nonnegative {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    clipMean 2 a b = (a^2+a*b+b^2)/3 := by
  by_cases h : a = b
  · subst b; simp [clipMean,clipPower,max_eq_right ha]; ring
  have h₁ := sub_ne_zero.mpr (Ne.symm h)
  norm_num [clipMean,h,clipPower,max_eq_right ha,max_eq_right hb]
  field_simp
  ring

theorem triangle_nonnegative {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    clipArea a b c = (a+b+c)/3 := by
  by_cases h : a = c
  · subst c
    by_cases h' : a = b
    · subst b; simp [clipArea,max_eq_right ha]; ring
    rw [clipArea,if_pos rfl,if_neg h',linear_nonnegative ha hb,quadratic_nonnegative ha hb]
    have h₁ := sub_ne_zero.mpr (Ne.symm h')
    field_simp
    ring
  rw [clipArea,if_neg h,quadratic_nonnegative hc hb,quadratic_nonnegative ha hb]
  have h₁ := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

theorem sorted_line {a b : ℝ} (h : a ≤ b) : clipMean 1 a b = sortedLineMean a b := by
  rw [sortedLineMean]
  split
  · next hb => exact clip_zero (h.trans hb) hb one_ne_zero
  · next hb =>
    split
    · next ha => exact linear_nonnegative ha (le_of_not_ge hb)
    · next ha =>
      have hb' := lt_of_not_ge hb
      have ha' := lt_of_not_ge ha
      norm_num [clipMean,(ha'.trans hb').ne,clipPower,max_eq_left ha'.le,max_eq_right hb'.le]

theorem only_positive {a b c : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hc : 0 < c) :
    clipArea a b c = c^3 / (3*(c-a)*(c-b)) := by
  have h₁ := sub_ne_zero.mpr (ha.trans_lt hc).ne'
  have h₂ := sub_ne_zero.mpr (hb.trans_lt hc).ne'
  have h₃ := sub_ne_zero.mpr (hb.trans_lt hc).ne
  rw [clipArea,if_neg (ha.trans_lt hc).ne,clip_zero ha hb (by decide : 2 ≠ 0)]
  norm_num [clipMean,(hb.trans_lt hc).ne',clipPower,max_eq_left hb,max_eq_right hc.le]
  field_simp
  ring

theorem only_negative {a b c : ℝ} (ha : a < 0) (hb : 0 < b) (hc : 0 < c) :
    clipArea a b c = ((a+b+c)*(b-a)*(c-a)-a^3)/(3*(b-a)*(c-a)) := by
  rw [clipArea,if_neg (ha.trans hc).ne,quadratic_nonnegative hc.le hb.le]
  have h₁ := sub_ne_zero.mpr (ha.trans hb).ne'
  have h₂ := sub_ne_zero.mpr (ha.trans hc).ne'
  norm_num [clipMean,(ha.trans hb).ne,clipPower,max_eq_left ha.le,max_eq_right hb.le]
  field_simp
  ring

theorem sorted_area {a b c : ℝ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    clipArea a b c = sortedAreaMean a b c := by
  rw [sortedAreaMean]
  split
  · next hc =>
    have hb := h₂.trans hc
    have ha := h₁.trans hb
    simp [clipArea,max_eq_left ha,clip_zero ha hb,clip_zero hc hb]
  · next hc =>
    split
    · next ha => exact triangle_nonnegative ha (ha.trans h₁) (le_of_not_ge hc)
    · next ha =>
      split
      · next hb => exact only_positive (le_of_not_ge ha) hb (lt_of_not_ge hc)
      · next hb => exact only_negative (lt_of_not_ge ha) (lt_of_not_ge hb) (lt_of_not_ge hc)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.clip_zero
#print axioms Kasumi.Simplex.linear_nonnegative
#print axioms Kasumi.Simplex.quadratic_nonnegative
#print axioms Kasumi.Simplex.triangle_nonnegative
#print axioms Kasumi.Simplex.sorted_line
#print axioms Kasumi.Simplex.only_positive
#print axioms Kasumi.Simplex.only_negative
#print axioms Kasumi.Simplex.sorted_area
