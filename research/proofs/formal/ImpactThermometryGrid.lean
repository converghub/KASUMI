import ImpactThermometryRational

/-! A finite-precision design. If the threshold and both outputs must be
multiples of 1/1000, the three optimal settings are unique even on the full integer grid. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer

variable {i j k : ℤ} {r : ℝ}

theorem grid_error :
    BitBound (1087/1000) (33336/1000) (36101/1000) r ↔ 17673/2000 ≤ r := by
  rw [bit_local (by norm_num) (by norm_num)]
  norm_num [coldQuote,hotQuote,coldRadius,hotRadius,levelLo,levelHi]
  rw [abs_of_pos (by norm_num),abs_of_pos (by norm_num)]
  constructor
  · exact fun he => by linarith [he.2]
  exact fun he => ⟨by linarith,by linarith⟩

theorem grid_cut {y z : ℝ}
    (he : BitBound ((i:ℝ)/1000) y z (17673/2000)) : i = 1087 := by
  rcases lt_trichotomy i 1087 with hl|hl|hl
  · have hi : (i:ℝ) ≤ 1086 := by exact_mod_cast (show i ≤ 1086 by omega)
    have hh := (hot_risk (h := 1086/1000) (by norm_num) (by norm_num) z (17673/2000)).mp (by
      rintro F ⟨hf,ha,hT⟩
      exact (bit_split.mp he).2 F ⟨hf,ha,by linarith⟩)
    have hr := (le_add_of_nonneg_left (abs_nonneg _)).trans hh
    norm_num [hotRadius,levelHi] at hr
  · exact hl
  have hi : (1088:ℝ) ≤ i := by exact_mod_cast (show 1088 ≤ i by omega)
  have hh := (cold_risk (h := 1088/1000) (by norm_num) (by norm_num) y (17673/2000)).mp (by
    intro F hf ha hT
    exact (bit_split.mp he).1 F hf ha (by linarith))
  have hr := (le_add_of_nonneg_left (abs_nonneg _)).trans hh
  norm_num [coldRadius,levelLo] at hr

theorem grid_unique :
    BitBound ((i:ℝ)/1000) ((j:ℝ)/1000) ((k:ℝ)/1000) (17673/2000) ↔
      i = 1087 ∧ j = 33336 ∧ k = 36101 := by
  constructor
  · intro he
    obtain rfl := grid_cut he
    rw [bit_local (by norm_num) (by norm_num)] at he
    obtain ⟨hj,hk⟩ := he
    rw [←le_sub_iff_add_le,abs_le] at hj hk
    norm_num [coldQuote,hotQuote,coldRadius,hotRadius,levelLo,levelHi] at hj hk
    have ha : (33335:ℝ) < j ∧ (j:ℝ) < 33337 := by constructor <;> linarith [hj.1,hj.2]
    have hb : (36100:ℝ) < k ∧ (k:ℝ) < 36102 := by constructor <;> linarith [hk.1,hk.2]
    norm_cast at ha hb
    exact ⟨rfl,by omega,by omega⟩
  rintro ⟨rfl,rfl,rfl⟩
  push_cast
  exact grid_error.mpr le_rfl

theorem grid_minimax :
    (∃ i j k : ℤ, BitBound ((i:ℝ)/1000) ((j:ℝ)/1000) ((k:ℝ)/1000) r) ↔ 17673/2000 ≤ r := by
  constructor
  · rintro ⟨i,j,k,he⟩
    by_contra! hr
    obtain ⟨rfl,rfl,rfl⟩ := (grid_unique (i := i) (j := j) (k := k)).mp
      (fun F hf ha => (he F hf ha).trans hr.le)
    push_cast at he
    exact (not_le.mpr hr) (grid_error.mp he)
  intro hr
  refine ⟨1087,33336,36101,?_⟩
  push_cast
  exact grid_error.mpr hr

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.grid_error
#print axioms Kasumi.Impact.Envelope.Thermometer.grid_cut
#print axioms Kasumi.Impact.Envelope.Thermometer.grid_unique
#print axioms Kasumi.Impact.Envelope.Thermometer.grid_minimax
