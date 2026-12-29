import ImpactThermometryCurve

/-! The threshold optimum is inaccessible to rational settings. Rational settings
approach it from above, with a closed formula for the error due to rounding. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer

variable {h r : ℝ}

theorem comparison_regret (h : ℝ) :
    comparisonRadius h - bitRadius =
      if h ≤ bestCut then
        (bestCut-max h 0) * (1+(bestCut+max h 0)/4)
      else
        (min h (11/4)-bestCut) * (11/4-(min h (11/4)+bestCut)/2) := by
  unfold comparisonRadius bitRadius
  split
  · rw [cut_balance,hotRadius,levelHi,levelHi]
    ring
  rw [coldRadius,levelLo,levelLo]
  ring

theorem calibrated_optimum (hh : 0 < h) (hm : h ≤ 7/4) :
    BitBound h (coldQuote h) (hotQuote h) r ↔ comparisonRadius h ≤ r := by
  constructor
  · exact fun he => comparison_curve.mp ⟨_,_,he⟩
  rw [bit_local hh hm]
  simp only [sub_self,abs_zero,zero_add]
  intro hr
  obtain ⟨y,z,he⟩ := comparison_curve.mpr hr
  obtain ⟨hy,hz⟩ := (bit_local hh hm).mp he
  exact ⟨(le_add_of_nonneg_left (abs_nonneg _)).trans hy,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hz⟩

theorem rational_comparison :
    (∃ h y z : ℚ, BitBound h y z r) ↔ bitRadius < r := by
  constructor
  · rintro ⟨h,y,z,he⟩
    have hn : (h:ℝ) ≠ bestCut := fun hq => optimal_irrational.1 ⟨h,hq⟩
    exact (comparison_strict hn).trans_le (comparison_curve.mp ⟨_,_,he⟩)
  intro hr
  obtain ⟨h,hl,hu⟩ := exists_rat_btwn
    (lt_min cut_lt (show bestCut < bestCut+(r-bitRadius)/3 by linarith))
  obtain ⟨hm,hh⟩ := lt_min_iff.mp hu
  refine ⟨h,(49/2+(64-(305/16+(h-11/4)^2)))/2,
    (64-(79/2-2*h-h^2/2)+719/16)/2,?_⟩
  push_cast
  apply (calibrated_optimum (cut_pos.trans hl) hm.le).mpr
  have hd := comparison_regret h
  rw [if_neg (not_le.mpr hl),min_eq_left (by linarith : (h:ℝ) ≤ 11/4)] at hd
  linarith [mul_pos (sub_pos.mpr hl) (show 0 < (h:ℝ)+bestCut by linarith [cut_pos])]

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.comparison_regret
#print axioms Kasumi.Impact.Envelope.Thermometer.calibrated_optimum
#print axioms Kasumi.Impact.Envelope.Thermometer.rational_comparison
