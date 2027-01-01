import release_base

/-! Uniform real interval certificates for both release patterns.
The inverse terms of the squared speed decrease with either argument.
The polynomial terms increase, so the two parts use opposite corners. -/
noncomputable section
namespace Kasumi.Release
open Set

def crossedSquare (a b c d : ℝ) : ℝ :=
  (1/(a^2*b) + 1/(a*b^2) + 4*(c^2+c*d+d^2-1))/2

theorem enclose_speed {a b l r u v s t : ℝ}
    (ha : a ∈ Icc l r) (hb : b ∈ Icc u v)
    (hl : 0 < l) (hu : 0 < u) (ht : 0 ≤ t)
    (hlo : s^2 ≤ crossedSquare r v l u) (hhi : crossedSquare l u r v ≤ t^2) :
    S a b ∈ Icc s t := by
  obtain ⟨hal,har⟩ := ha
  obtain ⟨hbu,hbv⟩ := hb
  have h₁ := hl.trans_le hal
  have h₂ := hu.trans_le hbu
  have h₃ := h₁.trans_le har
  have h₄ := h₂.trans_le hbv
  unfold S
  unfold crossedSquare at hlo hhi
  refine ⟨Real.le_sqrt_of_sq_le (hlo.trans ?_), Real.sqrt_le_iff.mpr ⟨ht,le_trans ?_ hhi⟩⟩
  · gcongr
  · gcongr

theorem split_enclosure {y z : ℝ} (hy : y ∈ Icc 0.6 0.601) (hz : z ∈ Icc 0.978 0.982) :
    S x y ∈ Icc 2.072 2.076 ∧ S y z ∈ Icc 2.019 2.031 := by
  constructor
  · apply enclose_speed (a := x) (l := x) (r := x) ⟨le_rfl,le_rfl⟩ hy <;>
      norm_num [crossedSquare,x]
  · apply enclose_speed hy hz <;> norm_num [crossedSquare]

theorem direct_enclosure {z : ℝ} (hz : z ∈ Icc 0.978 0.982) :
    S x z ∈ Icc 2.007 2.016 := by
  apply enclose_speed (a := x) (l := x) (r := x) ⟨le_rfl,le_rfl⟩ hz <;>
    norm_num [crossedSquare,x]

theorem split_speed {y z : ℝ} (hy : y ∈ Icc 0.6 0.601) (hz : z ∈ Icc 0.978 0.982) :
    S x y ∈ Icc 2.06 2.09 ∧ S y z ∈ Icc 2.01 2.04 := by
  obtain ⟨h₁,h₂⟩ := split_enclosure hy hz
  exact ⟨Icc_subset_Icc (by norm_num) (by norm_num) h₁,
    Icc_subset_Icc (by norm_num) (by norm_num) h₂⟩

theorem direct_speed {z : ℝ} (hz : z ∈ Icc 0.978 0.982) :
    S x z ∈ Icc 2 2.03 :=
  Icc_subset_Icc (by norm_num) (by norm_num) (direct_enclosure hz)

theorem endpoint_jump : 0.07 ≤ D 0.978 ∧ D 0.982 ≤ 0.06 := by
  have hl : liquid 0.978 ≤ 0.907 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [P]⟩
  have hr : 0.921 ≤ liquid 0.982 :=
    Real.le_sqrt_of_sq_le (by norm_num [P])
  constructor
  · apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ (P 0.978 - 1)*(1 - 0.907)/4 := by norm_num [P]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hl 1) (by norm_num [P])) (by norm_num)
  · refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    calc
      _ ≤ (P 0.982 - 1)*(1 - 0.921)/4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hr 1) (by norm_num [P])) (by norm_num)
      _ ≤ _ := by norm_num [P]

theorem split_sign {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    0 < mismatch y 0.978 ∧ mismatch y 0.982 < 0 := by
  obtain ⟨hs,hl⟩ := split_enclosure hy (z := 0.978) ⟨le_rfl,by norm_num⟩
  have hr := (split_enclosure hy (z := 0.982) ⟨by norm_num,le_rfl⟩).2
  have hg : 0.079 ≤ x - y := by unfold x; linarith only [hy.2]
  have hh : x - y ≤ 0.08 := by unfold x; linarith only [hy.1]
  unfold mismatch U
  constructor
  · have ha := mul_le_mul hg hs.1 (by norm_num) (le_trans (by norm_num) hg)
    have hb : (0.978 - y)*S y 0.978 ≤ 0.378*2.031 :=
      mul_le_mul (by linarith only [hy.1]) hl.2 (le_trans (by norm_num) hl.1) (by norm_num)
    linarith only [ha,hb,endpoint_jump.1]
  · have ha := mul_le_mul hh hs.2 (le_trans (by norm_num) hs.1) (by norm_num)
    have hb : 0.381*2.019 ≤ (0.982 - y)*S y 0.982 :=
      mul_le_mul (by linarith only [hy.2]) hr.1 (by norm_num) (by linarith only [hy.2])
    linarith only [ha,hb,endpoint_jump.2]

theorem direct_sign : 0 < mismatch x 0.978 ∧ mismatch x 0.982 < 0 := by
  have hl := direct_enclosure (z := 0.978) ⟨le_rfl,by norm_num⟩
  have hr := direct_enclosure (z := 0.982) ⟨by norm_num,le_rfl⟩
  unfold mismatch U
  unfold x at *
  constructor
  · linarith only [hl.2,endpoint_jump.1]
  · linarith only [hr.1,endpoint_jump.2]

end Kasumi.Release
end
#print axioms Kasumi.Release.enclose_speed
#print axioms Kasumi.Release.split_enclosure
#print axioms Kasumi.Release.direct_enclosure
#print axioms Kasumi.Release.split_speed
#print axioms Kasumi.Release.direct_speed
#print axioms Kasumi.Release.endpoint_jump
#print axioms Kasumi.Release.split_sign
#print axioms Kasumi.Release.direct_sign
