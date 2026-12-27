import MedianHeatDivided

/-! Extending either end of a pair of matched triples increases the reciprocal gap. The proof uses finite differences and stays valid at zero separation. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def gap {K : Type} [_root_.Field K] (c q b s : K) :=
  fall c ((1-b)*q)-fall (c+b*s) q+fall (c+(1-b)*q+s) (b*q)

def span {K : Type} [_root_.Field K] (c q b : K) := gap c q b (1-q)

theorem gap_zero (c q b : ℝ) : gap c q b 0=0 := by
  unfold gap fall
  rw [mul_zero,add_zero,add_zero,show c+(1-b)*q+b*q=c+q by ring]
  ring

theorem grows_right (hc : 0<c) (hq : 0≤q) (hb : b∈Icc (0:ℝ) 1)
    (hs : 0≤s) (hu : s≤u) : gap c q b s≤gap c q b u := by
  have hp := mul_nonneg (sub_nonneg.mpr hb.2) hq
  have hz := mul_nonneg hb.1 hq
  have hs₁ := mul_nonneg (sub_nonneg.mpr hb.2) hs
  have hu₁ := mul_nonneg (sub_nonneg.mpr hb.2) (hs.trans hu)
  have hx := add_pos_of_pos_of_nonneg hc (mul_nonneg hb.1 hs)
  have hy := add_pos_of_pos_of_nonneg hc (mul_nonneg hb.1 (hs.trans hu))
  have hz₁ := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc hp) hs
  have hz₂ := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc hp) (hs.trans hu)
  have ha := kernel_identity hx hy hq
  have he := kernel_identity hz₁ hz₂ hz
  have ht := kernel_le hx hy hq (u:=c+(1-b)*q+s) (v:=c+(1-b)*q+u) (k:=b*q)
    (by linarith only [hp,hs₁]) (by linarith only [hp,hu₁])
    (by linarith only [hs₁]) (by linarith only [hu₁])
  have hi := mul_le_mul_of_nonneg_left ht (mul_nonneg (sub_nonneg.mpr hu) hz)
  unfold gap
  linarith only [ha,he,hi]

theorem grows_left (hc : 0<c) (hq : 0≤q) (hb : b∈Icc (0:ℝ) 1)
    (hs : 0≤s) (hx : 0≤x) : gap (c+x) q b s≤gap c q b (s+x) := by
  have hp := mul_nonneg (sub_nonneg.mpr hb.2) hq
  have hz := mul_nonneg hb.1 hq
  have hs₁ := mul_nonneg hb.1 hs
  have hs₂ := mul_nonneg hb.1 (add_nonneg hs hx)
  have hcx := add_pos_of_pos_of_nonneg hc hx
  have ha := kernel_identity hc hcx hp
  have he := kernel_identity (add_pos_of_pos_of_nonneg hc hs₂)
    (add_pos_of_pos_of_nonneg hcx hs₁) hq
  have ht := kernel_le hc hcx hp (u:=c+b*(s+x)) (v:=c+x+b*s) (k:=q)
    (by linarith only [hs₂]) (by linarith only [hs₁])
    (by linarith only [hs₂,hz]) (by linarith only [hs₁,hz])
  have hi := mul_le_mul_of_nonneg_left ht (mul_nonneg hx hp)
  unfold gap
  rw [show c+x+(1-b)*q+s=c+(1-b)*q+(s+x) by ring]
  linarith only [ha,he,hi]

theorem fill (hc : 0<c) (hq : 0≤q) (hb : b∈Icc (0:ℝ) 1)
    (hs : 0≤s) (hx : 0≤x) (he : x+q+s≤1) :
    0≤gap (c+x) q b s ∧ gap (c+x) q b s≤span c q b := by
  constructor
  · simpa only [gap_zero] using grows_right (add_pos_of_pos_of_nonneg hc hx) hq hb le_rfl hs
  exact (grows_left hc hq hb hs hx).trans (grows_right hc hq hb (add_nonneg hs hx)
    (by linarith only [he]))

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.gap_zero
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.grows_right
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.grows_left
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.fill
