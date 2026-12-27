import MedianHeatRoot

/-! An explicit rational formula on the diagonal supplies strict monotonicity without differentiating the optimizing split. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def liftDen (c z : ℝ) := c*(c+1)+z*(z/(c+3*z))*(3*c+2+z)

theorem lift_pos (hc : 0<c) (hz : 0≤z) : 0<liftDen c z := by
  unfold liftDen
  positivity

theorem lift_strict (hc : 0<c) (hx : 0≤x) (h : x<y) : liftDen c x<liftDen c y := by
  have hy := hx.trans_lt h
  have hu : x/(c+3*x)<y/(c+3*y) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h hc]
  have hf := mul_lt_mul_of_nonneg_of_pos h hu.le hx (by positivity)
  unfold liftDen
  exact add_lt_add_left (mul_lt_mul_of_pos_of_nonneg' hf
    (by linarith only [h]) (by positivity) (by positivity)) _

theorem diag_den (hc : 0<c) (ht : t∈Icc (0:ℝ) 1) :
    span c t t=fall c 1-pole (liftDen c (t*(1-t))) := by
  have hz := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have ha := add_pos_of_pos_of_nonneg hc hz
  have hb := add_pos_of_pos_of_nonneg ha ht.1
  have he := add_pos_of_pos_of_nonneg ha (sub_nonneg.mpr ht.2)
  have hf := lift_pos hc hz
  have hg : 0<c+3*(t*(1-t)) := by positivity
  rw [rearrange,left,right,mul_comm (1-t) t]
  rw [sub_sub,sub_right_inj]
  unfold fall pole
  field_simp
  unfold liftDen
  field_simp
  ring

theorem diag_increases (hc : 0<c) (ht : 0≤t) (h : t<u) (hu : u≤1/2) :
    span c t t<span c u u := by
  have hx : t∈Icc (0:ℝ) 1 := ⟨ht,by linarith only [h,hu]⟩
  have hy : u∈Icc (0:ℝ) 1 := ⟨ht.trans h.le,by linarith only [hu]⟩
  have hz := mul_nonneg ht (sub_nonneg.mpr hx.2)
  have hv : t*(1-t)<u*(1-u) := by
    linarith only [mul_pos (sub_pos.mpr h) (show 0<1-u-t by linarith only [h,hu])]
  rw [diag_den hc hx,diag_den hc hy]
  exact sub_lt_sub_left (pole_strict (lift_pos hc hz) (lift_strict hc hz hv)) _

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.lift_pos
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.lift_strict
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.diag_den
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.diag_increases
