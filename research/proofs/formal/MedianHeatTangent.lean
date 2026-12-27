import MedianHeatContact

/-! A secant bound gives certified value enclosures from any split interval and a global linear upper bound as width tends to zero. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def bound {K : Type} [_root_.Field K] (c q x y : K) :=
  span c q x+q*(1-q)*(y-x)*score c q x

theorem score_order (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) (hx : x∈Icc (0:ℝ) 1) :
    0≤score c q x ↔ x≤splitAt c q := by
  have h := split_root hc hq
  have hv := root_range hq h
  constructor
  · intro hs
    apply le_of_not_gt
    intro hy
    have hm := score_strict hc ⟨hq.1,by linarith only [hq.2]⟩ hv hx hy
    linarith only [hm,hs,h.2]
  intro hy
  exact h.2.ge.trans (secant_le hc (unit_of_half hq) hx hx hv hv hy hy)

theorem score_ceiling (hc : 0<c) (hq : q∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    score c q x≤kernel c c 0 := by
  have ht := le_add_of_nonneg_right (a:=c) (mul_nonneg (sub_nonneg.mpr hq.2) hx.1)
  have hu : c+0≤left c q x+q := by
    unfold left
    linarith only [ht,hq.1]
  have hs := kernel_le hc hc le_rfl ht ht hu hu
  have hr := right_pos hc hq.1 hx.2
  exact (sub_le_self _ (kernel_pos hr hr (sub_nonneg.mpr hq.2)).le).trans hs

theorem enclosure (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2))
    (hx : 0≤x) (hl : x≤splitAt c q) (hr : splitAt c q≤y) :
    span c q x≤peak c q ∧ peak c q≤bound c q x y ∧
      bound c q x y-span c q x≤q*(y-x)*kernel c c 0 := by
  have hb := root_range hq (split_root hc hq)
  have hx₁ : x∈Icc (0:ℝ) 1 := ⟨hx,hl.trans hb.2⟩
  have ht := unit_of_half hq
  have hs := (score_order hc hq hx₁).mpr hl
  have hu := mul_nonneg hq.1 (sub_nonneg.mpr ht.2)
  refine ⟨fixed_optimum hc hq hx₁,?_,?_⟩
  · rw [bound,←sub_le_iff_le_add',peak,quotient hc ht hx₁ hb]
    exact (mul_le_mul_of_nonneg_left (secant_le hc ht hx₁ hx₁ hx₁ hb le_rfl hl)
      (mul_nonneg hu (sub_nonneg.mpr hl))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right hr x) hu) hs)
  rw [bound,add_sub_cancel_left]
  have hq₁ := mul_le_of_le_one_right hq.1 (show 1-q≤1 by linarith only [hq.1])
  have hz := sub_nonneg.mpr (hl.trans hr)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hq₁ hz) (score_ceiling hc ht hx₁)
    hs (mul_nonneg hq.1 hz)

theorem linear_bound (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) :
    peak c q≤q*kernel c c 0 := by
  have hb := root_range hq (split_root hc hq)
  have hg := enclosure hc hq le_rfl hb.1 hb.2
  rw [(side_values c q).1,sub_zero,sub_zero,mul_one] at hg
  exact hg.2.1.trans hg.2.2

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.score_order
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.score_ceiling
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.enclosure
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.linear_bound
