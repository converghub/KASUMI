import ImpactThermometryBranch

/-! The balanced thermometer. The smaller root of 8h² - 120h + 121 sets equal
radii on the two branches. Their midpoints are the two heat estimates. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer

variable {h y z r : ℝ}

def BitBound (h y z r : ℝ) :=
  ∀ F, BoundedLaw 1 F → Reads A F →
    |dissipation A false true F - (if tval F (pair 1 0) ≤ h then y else z)| ≤ r

def bestCut := (30-Real.sqrt 658)/4
def bitRadius := (79/2-levelLo bestCut)/2

theorem cut_pos : 0 < bestCut := by
  unfold bestCut
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 658)]

theorem cut_lt : bestCut < 7/4 := by
  unfold bestCut
  nlinarith [Real.sqrt_nonneg 658,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 658)]

theorem cut_balance : 79/2-levelLo bestCut = levelHi bestCut - 305/16 := by
  unfold levelLo levelHi bestCut
  linear_combination -1/32 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 658)

theorem bit_closed_form : bitRadius = (19*Real.sqrt 658-346)/16 := by
  unfold bitRadius levelLo bestCut
  linear_combination -1/32 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 658)

theorem optimal_irrational : Irrational bestCut ∧ Irrational bitRadius := by
  have hi : Irrational (Real.sqrt 658) := by
    rw [irrational_sqrt_ofNat_iff]
    rintro ⟨n,he⟩
    rcases le_or_gt n 25 with hn|hn
    · nlinarith
    have hn' : 26 ≤ n := by omega
    nlinarith
  unfold bestCut
  rw [bit_closed_form]
  have ha := (hi.ratCast_sub 30).div_ratCast (by norm_num : (4:ℚ) ≠ 0)
  have hb := ((hi.ratCast_mul (by norm_num : (19:ℚ) ≠ 0)).sub_ratCast 346).div_ratCast
    (by norm_num : (16:ℚ) ≠ 0)
  norm_num at ha hb
  exact ⟨ha,hb⟩

theorem bit_split :
    BitBound h y z r ↔
    (∀ F, BoundedLaw 1 F → Reads A F → tval F (pair 1 0) ≤ h →
      |dissipation A false true F-y| ≤ r) ∧
    (∀ F, models h F → |dissipation A false true F-z| ≤ r) := by
  constructor
  · intro he
    constructor
    · intro F hf hr ht
      simpa only [if_pos ht] using he F hf hr
    rintro F ⟨hf,hr,ht⟩
    simpa only [if_neg (not_le.mpr ht)] using he F hf hr
  rintro ⟨hy,hz⟩ F hf hr
  split
  · exact hy F hf hr ‹_›
  exact hz F ⟨hf,hr,lt_of_not_ge ‹_›⟩

theorem bit_local (hh : 0 < h) (hm : h ≤ 7/4) :
    BitBound h y z r ↔ |y-coldQuote h| + coldRadius h ≤ r ∧
      |z-hotQuote h| + hotRadius h ≤ r := by
  rw [bit_split,cold_risk hh (by linarith),hot_risk hh.le hm]

theorem bit_at_cut :
    BitBound bestCut y z r ↔
      max |y-coldQuote bestCut| |z-hotQuote bestCut| + bitRadius ≤ r := by
  rw [bit_local cut_pos cut_lt.le,show coldRadius bestCut = bitRadius from rfl,
    show hotRadius bestCut = bitRadius by unfold hotRadius bitRadius; rw [cut_balance],
    ←le_sub_iff_add_le,←le_sub_iff_add_le,←le_sub_iff_add_le,max_le_iff]

theorem best_bit : ∀ F, BoundedLaw 1 F → Reads A F →
    |dissipation A false true F -
      (if tval F (pair 1 0) ≤ bestCut then coldQuote bestCut else hotQuote bestCut)| ≤
      bitRadius := by
  exact bit_at_cut.mpr (by simp)

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.cut_pos
#print axioms Kasumi.Impact.Envelope.Thermometer.cut_lt
#print axioms Kasumi.Impact.Envelope.Thermometer.cut_balance
#print axioms Kasumi.Impact.Envelope.Thermometer.bit_closed_form
#print axioms Kasumi.Impact.Envelope.Thermometer.optimal_irrational
#print axioms Kasumi.Impact.Envelope.Thermometer.bit_split
#print axioms Kasumi.Impact.Envelope.Thermometer.bit_local
#print axioms Kasumi.Impact.Envelope.Thermometer.bit_at_cut
#print axioms Kasumi.Impact.Envelope.Thermometer.best_bit
