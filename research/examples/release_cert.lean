import release_order
import release_bounds

/-! Directed rational enclosures at two separating markers. All decimal
endpoints are exact. Sign tests do not depend on rounded root estimates. -/
noncomputable section
namespace Kasumi.Release
open Set

theorem jump_enclosure {a l r u v : ℝ} (hp : 1 ≤ P a) (hr : 0 ≤ r)
    (hl : l^2 ≤ 1/P a) (hh : 1/P a ≤ r^2)
    (hu : u^2 ≤ (P a-1)*(1-r)/4) (hv : (P a-1)*(1-l)/4 ≤ v^2) (hn : 0 ≤ v) :
    D a ∈ Icc u v := by
  have hlo : l ≤ liquid a := Real.le_sqrt_of_sq_le hl
  have hhi : liquid a ≤ r := Real.sqrt_le_iff.mpr ⟨hr,hh⟩
  have h := sub_nonneg.mpr hp
  exact ⟨Real.le_sqrt_of_sq_le (hu.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hhi 1) h) (by norm_num))),
    Real.sqrt_le_iff.mpr ⟨hn,(div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hlo 1) h) (by norm_num)).trans hv⟩⟩

theorem direct_between : D 0.980262730 ∈ Icc 0.0641235557 0.0641235558 := by
  apply jump_enclosure (l := 0.91518893062) (r := 0.91518893063) <;> norm_num [P]

theorem split_between : D 0.980251486 ∈ Icc 0.0641572290 0.0641572291 := by
  apply jump_enclosure (l := 0.91514732929) (r := 0.91514732930) <;> norm_num [P]

theorem direct_marker : 0 < mismatch x 0.980262730 := by
  have h : S x 0.980262730 ≤ 2.0119831453 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [x]⟩
  unfold mismatch U
  have hv := direct_between.1
  unfold x at *
  linarith only [h,hv]

theorem split_marker : mismatch 0.601 0.980251486 < 0 := by
  have ha : S x 0.601 ≤ 2.0735108330 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [x]⟩
  have hb : 2.0249481301 ≤ S 0.601 0.980251486 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  unfold mismatch U
  have hv := split_between.2
  unfold x at *
  linarith only [ha,hb,hv]

theorem marker_gap : 0.00010855 < P 0.980251486 - P 0.980262730 ∧
    0.00003367 < D 0.980251486 - D 0.980262730 := by
  exact ⟨by norm_num [P],by linarith only [direct_between.2,split_between.1]⟩

end Kasumi.Release
end
#print axioms Kasumi.Release.jump_enclosure
#print axioms Kasumi.Release.direct_between
#print axioms Kasumi.Release.split_between
#print axioms Kasumi.Release.direct_marker
#print axioms Kasumi.Release.split_marker
#print axioms Kasumi.Release.marker_gap
