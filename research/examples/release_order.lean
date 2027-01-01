import release_base
import Mathlib.Tactic.LinearCombination

/-! Strict ordering of the release branches. The solid law need only be
monotone on the relevant stretch interval. The speed-gap identity compares
the two paths without subtracting nearly equal numerical roots. -/
noncomputable section
namespace Kasumi.Release
open Set

theorem secant_pos {a b : ℝ} (ha : 0.6 ≤ a) (hb : 0.6 ≤ b) :
    0 < (1/(a^2*b) + 1/(a*b^2) + 4*(a^2+a*b+b^2-1))/2 := by
  have h₁ : 0 < a := by linarith
  have h₂ : 0 < b := by linarith
  have h₃ : 0 < a^2+a*b+b^2-1 := by
    nlinarith [sq_nonneg (a-0.6),sq_nonneg (b-0.6),mul_nonneg
      (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  positivity

theorem S_sq {a b : ℝ} (ha : 0.6 ≤ a) (hb : 0.6 ≤ b) :
    2*(b-a)*(S a b)^2 = P a - P b := by
  have h₁ : 0 < a := by linarith
  have h₂ : 0 < b := by linarith
  rw [S,Real.sq_sqrt (secant_pos ha hb).le]
  unfold P
  field_simp
  ring

theorem P_anti : StrictAntiOn P (Ici 0.6) := by
  intro a ha b hb hab
  have hs : 0 < S a b := Real.sqrt_pos.mpr (secant_pos ha hb)
  rw [← sub_pos,← S_sq ha hb]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (sq_pos_of_pos hs)

theorem D_falls : StrictAntiOn D (Icc 0.978 0.982) := by
  intro a ha b hb hab
  have hp := P_anti (a := a) (b := b) (by apply mem_Ici.mpr; linarith only [ha.1])
    (by apply mem_Ici.mpr; linarith only [hb.1]) hab
  have h₁ : 1 < P b := by
    have hh := P_anti (a := b) (b := 1) (by apply mem_Ici.mpr; linarith only [hb.1])
      (by norm_num) (by linarith only [hb.2])
    simpa [P] using hh
  have h₂ := zero_lt_one.trans h₁
  have h₃ : liquid a < liquid b := Real.sqrt_lt_sqrt
    (one_div_nonneg.mpr (h₂.trans hp).le) (one_div_lt_one_div_of_lt h₂ hp)
  have h₄ : liquid b < 1 := by
    apply Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1) |>.mpr
    simpa using (div_lt_one h₂).mpr h₁
  have h₅ := sub_pos.mpr h₁
  have h₆ := sub_pos.mpr h₄
  apply Real.sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_nonneg_of_pos
    (sub_lt_sub_right hp 1) (sub_lt_sub_left h₃ 1).le h₅.le
    (sub_pos.mpr (h₃.trans h₄))) (by norm_num)

theorem mismatch_falls {y : ℝ} (hy : y ∈ Icc 0.6 0.68) :
    StrictAntiOn (mismatch y) (Icc 0.978 0.982) := by
  intro a ha b hb hab
  have ha' : 0.6 ≤ a := by linarith only [ha.1]
  have hb' : 0.6 ≤ b := ha'.trans hab.le
  have hya : y < a := by linarith only [hy.2,ha.1]
  have hp := P_anti (a := a) (b := b) ha' hb' hab
  have hp' := P_anti (a := y) (b := a) hy.1 ha' hya
  have sq (z : ℝ) (hz : 0.6 ≤ z) :
      ((z-y)*S y z)^2 = (z-y)*(P y-P z)/2 := by
    linear_combination (z-y)/2 * S_sq hy.1 hz
  have hsq : ((a-y)*S y a)^2 < ((b-y)*S y b)^2 := by
    rw [sq a ha',sq b hb']
    exact div_lt_div_of_pos_right (mul_lt_mul_of_nonneg_of_pos
      (sub_lt_sub_right hab y) (sub_lt_sub_left hp _).le (sub_pos.mpr hya).le
      (sub_pos.mpr (hp.trans hp'))) (by norm_num)
  have hg : (a-y)*S y a < (b-y)*S y b :=
    (abs_lt_of_sq_lt_sq' hsq (mul_nonneg (sub_pos.mpr (hya.trans hab)).le (Real.sqrt_nonneg _))).2
  unfold mismatch
  linarith only [hg,D_falls ha hb hab]

theorem mismatch_split_lt {y z : ℝ} (hy : y ∈ Icc 0.6 0.601) (hz : z ∈ Icc 0.978 0.982)
    (a : S x y ∈ Icc 2.06 2.09) (b : S y z ∈ Icc 2.01 2.04) :
    mismatch y z < mismatch x z := by
  have hx : 0.6 ≤ x := by norm_num [x]
  have hz' : 0.6 ≤ z := by linarith only [hz.1]
  have hxy : 0.079 ≤ x-y := by unfold x; linarith only [hy.2]
  have hxy' : x-y ≤ 0.08 := by unfold x; linarith only [hy.1]
  have hyz : 0.377 ≤ z-y := by linarith only [hy.2,hz.1]
  have hg : 0 < (z-y)*S y z-(x-y)*S x y := by
    have h₁ := mul_le_mul hyz b.1 (by norm_num) (by linarith only [hyz])
    have h₂ := mul_le_mul hxy' a.2 (by linarith only [a.1]) (by norm_num)
    linarith only [h₁,h₂]
  have gap : ((z-y)*S y z-(x-y)*S x y)^2 - ((z-x)*S x z)^2 =
      (z-y)*(x-y)*(S x y-S y z)^2 := by
    linear_combination (z-x)/2 * S_sq hx hy.1 + (z-x)/2 * S_sq hy.1 hz' -
      (z-x)/2 * S_sq hx hz'
  have hs : ((z-x)*S x z)^2 < ((z-y)*S y z-(x-y)*S x y)^2 := by
    rw [← sub_pos,gap]
    exact mul_pos (mul_pos (by linarith only [hyz]) (by linarith only [hxy]))
      (sq_pos_of_pos (by linarith only [a.1,b.2]))
  unfold mismatch
  linarith only [(abs_lt_of_sq_lt_sq' hs hg.le).2]

end Kasumi.Release
end
#print axioms Kasumi.Release.secant_pos
#print axioms Kasumi.Release.S_sq
#print axioms Kasumi.Release.P_anti
#print axioms Kasumi.Release.D_falls
#print axioms Kasumi.Release.mismatch_falls
#print axioms Kasumi.Release.mismatch_split_lt
