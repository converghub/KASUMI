import MedianHeatDiagonal

/-! The maximum over all splits is strictly increasing in the prescribed median separation up to one half. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def peak (c q : ℝ) := span c q (splitAt c q)

theorem ascend (hc : 0<c) (hq : q∈Icc (0:ℝ) 1)
    (ht : 0≤t) (h : t≤u) (hu : u≤1) (hs : 0≤score c q u) :
    span c q t≤span c q u := by
  have hx : t∈Icc (0:ℝ) 1 := ⟨ht,h.trans hu⟩
  have hy : u∈Icc (0:ℝ) 1 := ⟨ht.trans h,hu⟩
  rw [←sub_nonneg,quotient hc hq hx hy]
  exact mul_nonneg (mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2))
    (sub_nonneg.mpr h)) (hs.trans (secant_le hc hq hx hy hy hy h le_rfl))

theorem descend (hc : 0<c) (hq : q∈Icc (0:ℝ) 1)
    (ht : 0≤t) (h : t≤u) (hu : u≤1) (hs : score c q t≤0) :
    span c q u≤span c q t := by
  have hx : t∈Icc (0:ℝ) 1 := ⟨ht,h.trans hu⟩
  have hy : u∈Icc (0:ℝ) 1 := ⟨ht.trans h,hu⟩
  rw [←sub_nonpos,quotient hc hq hx hy]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)) (sub_nonneg.mpr h))
    ((secant_le hc hq hx hx hx hy le_rfl h).trans hs)

theorem fixed_optimum (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) (hb : b∈Icc (0:ℝ) 1) :
    span c q b≤peak c q := by
  have hr := split_root hc hq
  have hu := root_range hq hr
  rcases le_total b (splitAt c q) with h|h
  · exact ascend hc (unit_of_half hq) hb.1 h hu.2 hr.2.ge
  exact descend hc (unit_of_half hq) hu.1 h hb.2 hr.2.le

theorem ascending_side (hc : 0<c) (hq : q≤1/2) (ht : 0≤t) (h : t<u) (hu : u≤q) :
    span c q t<span c q u := by
  have hq₁ : 0<q := (ht.trans_lt h).trans_le hu
  have hq₂ : q<1 := by linarith only [hq]
  have hv : u∈Icc (0:ℝ) 1 := ⟨ht.trans h.le,hu.trans hq₂.le⟩
  have hf : q∈Icc (0:ℝ) 1 := ⟨hq₁.le,hq₂.le⟩
  have hg : 0≤score c q u :=
    (start_score hc ⟨hq₁.le,hq⟩).trans (secant_le hc hf hv hv hf hf hu hu)
  let v := (t+u)/2
  have htv : t<v := by unfold v;linarith only [h]
  have hvu : v<u := by unfold v;linarith only [h]
  have hy : v∈Icc (0:ℝ) 1 := ⟨ht.trans htv.le,hvu.le.trans hv.2⟩
  have hx : t∈Icc (0:ℝ) 1 := ⟨ht,h.le.trans hv.2⟩
  have hp := hg.trans_lt (score_strict hc ⟨hq₁.le,hq₂⟩ hy hv hvu)
  apply lt_of_lt_of_le _ (ascend hc hf hy.1 hvu.le hv.2 hg)
  rw [←sub_pos,quotient hc hf hx hy]
  exact mul_pos (mul_pos (mul_pos hq₁ (sub_pos.mpr hq₂)) (sub_pos.mpr htv))
    (hp.trans_le (secant_le hc hf hx hy hy hy htv.le le_rfl))

theorem peak_strict (hc : 0<c) (ht : 0≤t) (h : t<q) (hq : q≤1/2) :
    peak c t<peak c q := by
  have hq₁ : q∈Icc (0:ℝ) (1/2) := ⟨ht.trans h.le,hq⟩
  have ht₁ : t∈Icc (0:ℝ) (1/2) := ⟨ht,h.le.trans hq⟩
  have hr := split_root hc ht₁
  have hu := root_range ht₁ hr
  rw [peak,symmetry]
  rcases lt_or_ge (splitAt c t) q with hh|hh
  · have hw := ascend hc hu ht hr.1.1 hu.2 (start_score hc ⟨hu.1,hr.1.2⟩)
    exact (hw.trans_lt (diag_increases hc hu.1 hh hq)).trans_le
      (fixed_optimum hc hq₁ (unit_of_half hq₁))
  apply lt_of_lt_of_le (ascending_side hc hr.1.2 ht h hh)
  rw [symmetry]
  exact fixed_optimum hc hq₁ hu

theorem peak_mono (hc : 0<c) (ht : 0≤t) (h : t≤q) (hq : q≤1/2) :
    peak c t≤peak c q := by
  rcases h.eq_or_lt with he|he
  · rw [he]
  exact (peak_strict hc ht he hq).le

theorem peak_zero (c : ℝ) : peak c 0=0 := by simp [peak,span,gap,fall]

theorem peak_nonneg (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) : 0≤peak c q := by
  simpa only [peak_zero] using peak_mono hc le_rfl hq.1 hq.2

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.ascend
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.descend
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.fixed_optimum
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.ascending_side
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.peak_strict
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.peak_mono
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.peak_zero
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.peak_nonneg
