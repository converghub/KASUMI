import medium_ann_heatrecord_log

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Material Set Driven

/-! Bounds for the three bulk rates. The common variable w is the
squared contact radius at time five quarters. -/
theorem saved_drag {w y : ℝ} (h : InnerBand w)
    (hy : y ∈ Icc (53796267157/10^11) (53796267172/10^11)) :
    |3320859907384825/576460752303423488 - 1/4*(8/5*w)^2*y| ≤ 25/10^13 := by
  have lo := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 129352357253/10^12)
    h.1 2) hy.1 (by norm_num) (sq_nonneg w)
  have hi := mul_le_mul (pow_le_pow_left₀ (by linarith [h.1] : 0 ≤ w)
    h.2 2) hy.2 (by linarith [hy.1]) (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith

theorem saved_liquid {w : ℝ} (h : InnerBand w) :
    |7862511541648345/576460752303423488 -
      2*(1/32)*(8/5*w)^2*(1/w-1/(w+1/4))| ≤ 13/10^13 := by
  have hw : 0 < w := by linarith [h.1]
  have he : 2*(1/32)*(8/5*w)^2*(1/w-1/(w+1/4)) = w/(25*(w+1/4)) := by
    field_simp
    ring
  rw [he,abs_le]
  constructor
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith [h.2]
  · rw [sub_le_comm,le_div_iff₀ (by positivity)]
    linarith [h.1]

theorem saved_solid {w : ℝ} (h : InnerBand w) :
    |4626288397713935/576460752303423488 -
      2*(1/16)*(8/5*w)^2*(1/(w+1/4)-1/(w+3/4))| ≤ 18/10^13 := by
  have hw : 0 < w := by linarith [h.1]
  have he : 2*(1/16)*(8/5*w)^2*(1/(w+1/4)-1/(w+3/4)) =
      4*w^2/(25*(w+1/4)*(w+3/4)) := by
    field_simp
    ring
  rw [he,abs_le]
  constructor
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith [h.2,mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ w-1/10 by linarith [h.1])]
  · rw [sub_le_comm,le_div_iff₀ (by positivity)]
    linarith [h.1,mul_nonneg (sub_nonneg.mpr h.1) (show 0 ≤ w-1/10 by linarith [h.1])]

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.saved_drag
#print axioms Kasumi.FreeBoundary.Medium.Annulus.saved_liquid
#print axioms Kasumi.FreeBoundary.Medium.Annulus.saved_solid
