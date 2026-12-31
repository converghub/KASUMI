import ImpactThermometryLevel

/-! Sharp branch intervals before the two temperature curves leave the active rows.
For cold realizations the upper quote has temperature zero. For hot realizations the
lower quote has temperature 11/4. Interpolation gives a strict reading in either case. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Set

variable {h q : ℝ}

theorem early_cold (hh : 0 < h) (hm : h ≤ 11/4) :
    (∃ F, BoundedLaw 1 F ∧ Reads A F ∧ tval F (pair 1 0) ≤ h ∧
      dissipation A false true F = q) ↔ q ∈ Ioo (49/2) (64-levelLo h) := by
  constructor
  · rintro ⟨F,hf,hr,hT,rfl⟩
    have hq := plain_heat.mp ⟨F,hf,hr,rfl⟩
    refine ⟨hq.1,?_⟩
    rw [heat_eq hr]
    have hs : levelLo h ≤ levelLo (tval F (pair 1 0)) := by
      rcases hT.eq_or_lt with he|he
      · rw [he]
      exact (levelLo_anti he hm).le
    exact sub_lt_sub_left (hs.trans_lt (energy_strip hf hr).1) 64
  rintro ⟨hl,hu⟩
  have hhigh := plain_high.feasible
  rw [←sensor_zero] at hhigh
  obtain ⟨F,hf,hr,he,a,b,_,hb,hab,hT⟩ := interpolate_level
    (levelLo_feasible hh.le hm) hhigh (by dsimp; linarith) hh
    (show 64-q ∈ Ioo (levelLo h) (79/2) from ⟨by linarith,by linarith⟩)
  dsimp at hT
  exact ⟨F,hf,hr,by linarith [mul_pos hb hh,congrArg (· * h) hab],
    by rw [heat_eq hr,he,sub_sub_cancel]⟩

theorem early_hot (hh : 0 ≤ h) (hm : h ≤ 7/4) :
    (∃ F, models h F ∧ dissipation A false true F = q) ↔
      q ∈ Ioo (64-levelHi h) (719/16) := by
  constructor
  · rintro ⟨F,⟨hf,hr,hT⟩,rfl⟩
    refine ⟨?_,(plain_heat.mp ⟨F,hf,hr,rfl⟩).2⟩
    rw [heat_eq hr]
    exact sub_lt_sub_left ((energy_strip hf hr).2.trans (levelHi_anti hh hT)) 64
  rintro ⟨hl,hu⟩
  have hlow := plain_low.feasible
  rw [←sensor_zero] at hlow
  obtain ⟨F,hf,hr,he,a,b,ha,_,hab,hT⟩ := interpolate_level
    hlow (levelHi_feasible hh hm) (by norm_num) (by norm_num)
    (show 64-q ∈ Ioo (305/16) (levelHi h) from ⟨by linarith,by linarith⟩)
  dsimp at hT
  exact ⟨F,⟨hf,hr,by linarith [mul_pos ha (show 0 < 11/4-h by linarith),congrArg (· * h) hab]⟩,
    by rw [heat_eq hr,he,sub_sub_cancel]⟩

theorem cold_nonempty (hh : 0 < h) (hm : h ≤ 11/4) : 49/2 < 64-levelLo h := by
  have hl := levelLo_anti hh hm
  norm_num [levelLo] at hl ⊢
  linarith

theorem hot_nonempty (hh : 0 ≤ h) (hm : h ≤ 7/4) : 64-levelHi h < 719/16 := by
  have hl := level_gap hh hm
  unfold levelLo at hl
  linarith [sq_nonneg (h-11/4)]

def coldQuote (h : ℝ) := (49/2+(64-levelLo h))/2
def hotQuote (h : ℝ) := (64-levelHi h+719/16)/2
def coldRadius (h : ℝ) := (79/2-levelLo h)/2
def hotRadius (h : ℝ) := (levelHi h-305/16)/2

theorem cold_risk (hh : 0 < h) (hm : h ≤ 11/4) (y r : ℝ) :
    (∀ F, BoundedLaw 1 F → Reads A F → tval F (pair 1 0) ≤ h →
      |dissipation A false true F-y| ≤ r) ↔ |y-coldQuote h| + coldRadius h ≤ r := by
  have hs := Interface.Germ.open_minimax (cold_nonempty hh hm) y r
  rw [show (64-levelLo h-49/2)/2 = coldRadius h by unfold coldRadius; ring] at hs
  rw [coldQuote,←hs]
  constructor
  · intro he q hq
    obtain ⟨F,hf,hr,hT,rfl⟩ := (early_cold hh hm).mpr hq
    exact he F hf hr hT
  exact fun he F hf hr hT => he _ ((early_cold hh hm).mp ⟨F,hf,hr,hT,rfl⟩)

theorem hot_risk (hh : 0 ≤ h) (hm : h ≤ 7/4) (z r : ℝ) :
    (∀ F, models h F → |dissipation A false true F-z| ≤ r) ↔
      |z-hotQuote h| + hotRadius h ≤ r := by
  have hs := Interface.Germ.open_minimax (hot_nonempty hh hm) z r
  rw [show (719/16-(64-levelHi h))/2 = hotRadius h by unfold hotRadius; ring] at hs
  rw [hotQuote,←hs]
  constructor
  · intro he q hq
    obtain ⟨F,hf,rfl⟩ := (early_hot hh hm).mpr hq
    exact he F hf
  exact fun he F hf => he _ ((early_hot hh hm).mp ⟨F,hf,rfl⟩)

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.early_cold
#print axioms Kasumi.Impact.Envelope.Thermometer.early_hot
#print axioms Kasumi.Impact.Envelope.Thermometer.cold_nonempty
#print axioms Kasumi.Impact.Envelope.Thermometer.hot_nonempty
#print axioms Kasumi.Impact.Envelope.Thermometer.cold_risk
#print axioms Kasumi.Impact.Envelope.Thermometer.hot_risk
