import MedianHeatExpansion

/-! For positive separation and an interior split, extending the right boundary strictly increases the reciprocal gap. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
theorem strict_kernel (hx : 0<x) (hy : 0<y) (hh : 0≤h)
    (hu : x<u) (hv : y≤v) (hk : x+h≤u+k) (hs : y+h≤v+k) :
    kernel u v k<kernel x y h := by
  have hp : 0<x+h := by linarith only [hx,hh]
  have hq : 0<y+h := by linarith only [hy,hh]
  exact mul_lt_mul_of_pos_of_nonneg' (add_lt_add_of_lt_of_le (pole_strict hx hu) (pole_le hq hs))
    (mul_le_mul (pole_le hy hv) (pole_le hp hk)
      (pole_pos (hp.trans_le hk)).le (pole_pos hy).le)
    (mul_pos (pole_pos (hy.trans_le hv)) (pole_pos (hp.trans_le hk)))
    (add_pos (pole_pos hx) (pole_pos hq)).le

theorem extend_strict (hc : 0<c) (hq : 0<q) (hb : b∈Ioo (0:ℝ) 1)
    (hs : 0≤s) (hu : s<u) : gap c q b s<gap c q b u := by
  have hp := mul_pos (sub_pos.mpr hb.2) hq
  have hz := mul_pos hb.1 hq
  have hs₁ := mul_nonneg (sub_nonneg.mpr hb.2.le) hs
  have hu₁ := mul_nonneg (sub_nonneg.mpr hb.2.le) (hs.trans hu.le)
  have hx := add_pos_of_pos_of_nonneg hc (mul_nonneg hb.1.le hs)
  have hy := add_pos_of_pos_of_nonneg hc (mul_nonneg hb.1.le (hs.trans hu.le))
  have hz₁ := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc hp.le) hs
  have hz₂ := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc hp.le) (hs.trans hu.le)
  have ha := kernel_identity hx hy hq.le
  have he := kernel_identity hz₁ hz₂ hz.le
  have ht := strict_kernel hx hy hq.le (u:=c+(1-b)*q+s) (v:=c+(1-b)*q+u) (k:=b*q)
    (by linarith only [hp,hs₁]) (by linarith only [hp,hu₁])
    (by linarith only [hs₁]) (by linarith only [hu₁])
  have hi := mul_lt_mul_of_pos_left ht (mul_pos (sub_pos.mpr hu) hz)
  unfold gap
  linarith only [ha,he,hi]

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.strict_kernel
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.extend_strict
