import MedianHeatTransfer

/-! A simple upper bound linear in the target fraction for sufficiently broad pressure bands. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
theorem fall_order (hx : 0<x) (hy : x≤y) (hh : 0≤h) : fall y h≤fall x h := by
  rw [←sub_nonneg,kernel_identity hx (hx.trans_le hy) hh]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) hh)
    (kernel_pos hx (hx.trans_le hy) hh).le

theorem ceiling (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) : peak c q≤fall c q := by
  have hb := root_range hq (split_root hc hq)
  have hh := (unit_of_half hq).2
  have hx := left_pos hc hh hb.1
  have hy := right_pos hc hq.1 hb.2
  have hf := fall_order hy (y:=c+q) (by
    unfold right
    linarith only [mul_nonneg hq.1 hb.1]) (sub_nonneg.mpr hh)
  have hg : 0≤fall (left c q (splitAt c q)) q :=
    sub_nonneg.mpr (pole_le hx (le_add_of_nonneg_right hq.1))
  have he : fall c q+fall (c+q) (1-q)=fall c 1 := by
    unfold fall
    rw [show c+q+(1-q)=c+1 by ring]
    ring
  rw [peak,rearrange]
  linarith only [he,hf,hg]

theorem broad_baseline (hc : 0<c) (hx : 0<x) (h : c+2*q≤x/4) (hq : 0≤q) :
    fall c q<baseline c x := by
  have he : 2*pole (c+x/4)≤pole (c+q) := by
    unfold pole
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  have hg := pole_le (show 0<c+3*x/4 by positivity)
    (show c+3*x/4≤c+x by linarith only [hx])
  have hv := pole_pos (show 0<c+x by positivity)
  rw [baseline,fall]
  linarith only [he,hg,hv]

theorem broad_peak (hc : 0<c) (hx : x∈Ioo (0:ℝ) 1) (hb : c≤x/8) :
    peak c (reach (x/32))<baseline c x := by
  have he : reach (x/32)=x/16 := by
    rw [reach,min_eq_left (by linarith only [hx.2])]
    ring
  have hq : x/16∈Icc (0:ℝ) (1/2) := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [he]
  exact (ceiling hc hq).trans_lt (broad_baseline hc hx.1 (by linarith only [hb]) hq.1)

theorem old_cap (hx : x∈Ioo (0:ℝ) 1) (hd : 0≤d)
    (he : Median.radius d≤FiniteWidth.CubicWindow.target x) :
    d≤x^3/4 := by
  have hp : x^3<1 := pow_lt_one₀ hx.1.le hx.2 (by decide)
  unfold FiniteWidth.CubicWindow.target at he
  rcases le_total d (1/4) with ht|ht
  · rw [cost_narrow ht] at he
    linarith only [he,mul_nonneg hd (show 0≤1/4-d by linarith only [ht])]
  rw [cost_wide ht] at he
  linarith only [hp,he]

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.fall_order
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.ceiling
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.broad_baseline
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.broad_peak
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.old_cap
