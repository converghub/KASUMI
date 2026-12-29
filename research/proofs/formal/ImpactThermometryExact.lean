import ImpactThermometryLevel

/-! Exact thermometry still leaves a positive recovery radius. A single affine
function of temperature attains it with quadratic slack away from 7/6. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Set

variable {T r : ℝ} {g : ℝ → ℝ} {F : Plane → ℝ}

def ExactBound (g : ℝ → ℝ) (r : ℝ) :=
  ∀ F, BoundedLaw 1 F → Reads A F →
    |dissipation A false true F - g (tval F (pair 1 0))| ≤ r

def exactQuote (T : ℝ) := 563/18 + 19*T/6

theorem outer_interval (hf : BoundedLaw 1 F) (hr : Reads A F) :
    let t := tval F (pair 1 0)
    dissipation A false true F ∈ Ioo (exactQuote t - 179/24 + (t-7/6)^2/2)
      (exactQuote t + 179/24 - (t-7/6)^2) := by
  obtain ⟨hl,hh⟩ := energy_strip hf hr
  rw [heat_eq hr]
  unfold levelLo at hl
  unfold levelHi at hh
  dsimp [exactQuote]
  constructor <;> linarith

theorem exact_slack (hf : BoundedLaw 1 F) (hr : Reads A F) :
    let t := tval F (pair 1 0)
    |dissipation A false true F - exactQuote t| + (t-7/6)^2/2 < 179/24 := by
  obtain ⟨hl,hh⟩ := outer_interval hf hr
  dsimp only
  rw [←lt_sub_iff_add_lt,abs_lt]
  constructor <;> linarith [sq_nonneg (tval F (pair 1 0)-7/6)]

theorem best_exact : ExactBound exactQuote (179/24) := by
  intro F hf hr
  exact (le_add_of_nonneg_right (by positivity)).trans (exact_slack hf hr).le

theorem exact_local (ht : 0 < T) (hm : T ≤ 7/4) (he : ExactBound g r) :
    179/24 - r - (T-7/6)^2 ≤ g T - exactQuote T ∧
    g T - exactQuote T ≤ r - 179/24 + (T-7/6)^2/2 := by
  obtain ⟨hl,hh⟩ := (level_risk ht hm (g T) r).mp (by
    intro F hf hr hT
    simpa only [hT] using he F hf hr)
  unfold levelLo at hh
  unfold levelHi at hl
  unfold exactQuote
  constructor <;> linarith

theorem exact_peak (he : ExactBound g r) :
    |g (7/6)-1259/36| + 179/24 ≤ r := by
  obtain ⟨hl,hh⟩ := exact_local (T := 7/6) (by norm_num) (by norm_num) he
  unfold exactQuote at hl hh
  rw [←le_sub_iff_add_le,abs_le]
  constructor <;> linarith

theorem exact_minimax : (∃ g, ExactBound g r) ↔ 179/24 ≤ r := by
  constructor
  · rintro ⟨g,he⟩
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (exact_peak he)
  exact fun hr => ⟨exactQuote,fun F hf ha => (best_exact F hf ha).trans hr⟩

theorem exact_value (he : ExactBound g (179/24)) : g (7/6) = 1259/36 := by
  have hp := exact_peak he
  rwa [add_le_iff_nonpos_left,abs_nonpos_iff,sub_eq_zero] at hp

theorem exact_quadratic (a : ℝ) :
    ExactBound (fun T => exactQuote T + a*(T-7/6)^2) (179/24) ↔ a ∈ Icc (-1) (1/2) := by
  constructor
  · intro he
    obtain ⟨hl,hh⟩ := exact_local (T := 1) (by norm_num) (by norm_num) he
    constructor <;> linarith
  rintro ⟨hl,hh⟩ F hf hr
  obtain ⟨ha,hb⟩ := outer_interval hf hr
  rw [abs_le]
  have hsq := sq_nonneg (tval F (pair 1 0)-7/6)
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hh hsq],
    by linarith [mul_le_mul_of_nonneg_right hl hsq]⟩

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.outer_interval
#print axioms Kasumi.Impact.Envelope.Thermometer.exact_slack
#print axioms Kasumi.Impact.Envelope.Thermometer.best_exact
#print axioms Kasumi.Impact.Envelope.Thermometer.exact_local
#print axioms Kasumi.Impact.Envelope.Thermometer.exact_peak
#print axioms Kasumi.Impact.Envelope.Thermometer.exact_minimax
#print axioms Kasumi.Impact.Envelope.Thermometer.exact_value
#print axioms Kasumi.Impact.Envelope.Thermometer.exact_quadratic
