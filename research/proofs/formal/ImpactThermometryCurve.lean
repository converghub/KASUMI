import ImpactThermometryDesign

/-! Optimal comparison risk for every real threshold, including empty branches.
On the left of the balance point the hot branch controls the risk. On the right
the cold branch controls it. The other decoder can be kept at its balanced value. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer

variable {h y z r : ℝ}

def comparisonRadius (h : ℝ) :=
  if h ≤ bestCut then hotRadius (max h 0) else coldRadius (min h (11/4))

theorem left_comparison (hh : h ≤ bestCut) :
    (∃ y z : ℝ, BitBound h y z r) ↔ hotRadius (max h 0) ≤ r := by
  have ht := le_max_right h (0 : ℝ)
  have hm := max_le hh cut_pos.le
  have hc := hm.trans cut_lt.le
  constructor
  · rintro ⟨y,z,he⟩
    have hs := (hot_risk ht hc z r).mp (by
      rintro F ⟨hf,ha,hT⟩
      exact (bit_split.mp he).2 F ⟨hf,ha,(le_max_left h 0).trans_lt hT⟩)
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hs
  intro hr
  have hl : bitRadius ≤ hotRadius (max h 0) := by
    rw [bitRadius,cut_balance,hotRadius]
    rcases hm.eq_or_lt with hs|hs
    · rw [hs]
    linarith [levelHi_anti ht hs]
  refine ⟨coldQuote bestCut,hotQuote (max h 0),bit_split.mpr ⟨?_,?_⟩⟩
  · intro F hf ha hT
    have hs := (bit_split.mp (show BitBound _ _ _ _ from best_bit)).1 F hf ha (hT.trans hh)
    exact hs.trans (hl.trans hr)
  rintro F ⟨hf,ha,hT⟩
  have hT' := max_lt hT ((hf (pair 1 0)).1.gradient.2 : 0 < tval F (pair 1 0))
  exact (hot_risk ht hc _ _).mpr (by simpa using hr) F ⟨hf,ha,hT'⟩

theorem right_comparison (hh : bestCut ≤ h) :
    (∃ y z : ℝ, BitBound h y z r) ↔ coldRadius (min h (11/4)) ≤ r := by
  have ht : bestCut ≤ min h (11/4) := le_min hh (by linarith [cut_lt])
  have hm := min_le_right h (11/4 : ℝ)
  have hc := cut_pos.trans_le ht
  constructor
  · rintro ⟨y,z,he⟩
    have hs := (cold_risk hc hm y r).mp (by
      intro F hf ha hT
      exact (bit_split.mp he).1 F hf ha (hT.trans (min_le_left h _)))
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hs
  intro hr
  have hl : bitRadius ≤ coldRadius (min h (11/4)) := by
    rw [bitRadius,coldRadius]
    rcases ht.eq_or_lt with hs|hs
    · rw [hs]
    linarith [levelLo_anti hs hm]
  refine ⟨coldQuote (min h (11/4)),hotQuote bestCut,bit_split.mpr ⟨?_,?_⟩⟩
  · intro F hf ha hT
    rcases le_total h (11/4) with hs|hs
    · exact (cold_risk hc hm _ _).mpr (by simpa using hr) F hf ha (le_min hT (hT.trans hs))
    rw [min_eq_right hs] at hr ⊢
    have hq := plain_heat.mp ⟨F,hf,ha,rfl⟩
    norm_num [coldRadius,coldQuote,levelLo,abs_le] at hr ⊢
    constructor <;> linarith [hq.1,hq.2]
  rintro F ⟨hf,ha,hT⟩
  have hs := (bit_split.mp (show BitBound _ _ _ _ from best_bit)).2 F ⟨hf,ha,hh.trans_lt hT⟩
  exact hs.trans (hl.trans hr)

theorem comparison_curve :
    (∃ y z : ℝ, BitBound h y z r) ↔ comparisonRadius h ≤ r := by
  unfold comparisonRadius
  split
  · exact left_comparison ‹_›
  exact right_comparison (le_of_not_ge ‹_›)

theorem comparison_cut : comparisonRadius bestCut = bitRadius := by
  rw [comparisonRadius,if_pos le_rfl,max_eq_left cut_pos.le,hotRadius,bitRadius,cut_balance]

theorem comparison_strict (hn : h ≠ bestCut) : bitRadius < comparisonRadius h := by
  rw [comparisonRadius,bitRadius]
  split
  · rw [hotRadius,cut_balance]
    have hs := max_lt (lt_of_le_of_ne ‹_› hn) cut_pos
    linarith [levelHi_anti (le_max_right h 0) hs]
  rw [coldRadius]
  have hs : bestCut < min h (11/4) := lt_min (lt_of_not_ge ‹_›) (by linarith [cut_lt])
  linarith [levelLo_anti hs (min_le_right _ _)]

theorem comparison_minimax :
    (∃ h y z : ℝ, BitBound h y z r) ↔ bitRadius ≤ r := by
  constructor
  · rintro ⟨h,y,z,he⟩
    have hs := comparison_curve.mp ⟨y,z,he⟩
    by_cases hn : h = bestCut
    · rwa [hn,comparison_cut] at hs
    exact (comparison_strict hn).le.trans hs
  exact fun hr => ⟨bestCut,comparison_curve.mpr (comparison_cut.trans_le hr)⟩

theorem comparison_unique :
    BitBound h y z bitRadius ↔ h = bestCut ∧ y = coldQuote bestCut ∧ z = hotQuote bestCut := by
  constructor
  · intro he
    have hh : h = bestCut := by
      by_contra hn
      exact (not_le.mpr (comparison_strict hn)) (comparison_curve.mp ⟨y,z,he⟩)
    subst h
    have hs := bit_at_cut.mp he
    rw [add_le_iff_nonpos_left,max_le_iff,abs_nonpos_iff,abs_nonpos_iff,sub_eq_zero,
      sub_eq_zero] at hs
    exact ⟨rfl,hs⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact best_bit

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.left_comparison
#print axioms Kasumi.Impact.Envelope.Thermometer.right_comparison
#print axioms Kasumi.Impact.Envelope.Thermometer.comparison_curve
#print axioms Kasumi.Impact.Envelope.Thermometer.comparison_cut
#print axioms Kasumi.Impact.Envelope.Thermometer.comparison_strict
#print axioms Kasumi.Impact.Envelope.Thermometer.comparison_minimax
#print axioms Kasumi.Impact.Envelope.Thermometer.comparison_unique
