import ImpactFourOmit

/-! Sharpness with fixed compressive shock data. The heat interval and the
necessity of all four probes hold with both shock germs supplied for free. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Four
open Filter Set Site
open scoped Topology

def m := Real.sqrt (16/3)
def rate (u : ℝ) := m * (43-u)
def heats (S : Set Plane) : Set ℝ :=
  {q | ∃ F, Good cone F ∧ Fits S F ∧ heat ends m F = q}

def localHeats (S : Set Plane) : Set ℝ :=
  {q | ∃ F, Stable F ∧ Fits S F ∧ heat ends m F = q}

theorem m_pos : 0 < m := by unfold m; positivity

theorem m_sq : m^2 = 16/3 := Real.sq_sqrt (by norm_num)

variable {F : Plane → ℝ} {S : Set Plane}

theorem endpoint_data (h : Matches ends F) :
    F ends.L = 7 ∧ F ends.R = 43 ∧
    pval F ends.L = 4 ∧ pval F ends.R = 20 ∧
    tval F ends.L = 2 ∧ tval F ends.R = 10 := by
  have hl : F =ᶠ[𝓝 (x L)] F0 := h.1
  have hr : F =ᶠ[𝓝 (x R)] F0 := h.2
  simp only [ends, hl.eq_of_nhds, hr.eq_of_nhds, pval, tval, hl.fderiv_eq, hr.fderiv_eq,
    (reference_data L).1, (reference_data R).1, (reference_data L).2, (reference_data R).2]
  norm_num [g, data, slope_apply, fst, snd]

theorem shock (h : Matches ends F) :
    0 < m ∧ 0 < ends.R 0 ∧ ends.R 0 < ends.L 0 ∧ ends.L 1 < ends.R 1 ∧
    0 < m * (ends.R 1 - ends.L 1) ∧
    m^2 * (ends.L 0 - ends.R 0) = pval F ends.R - pval F ends.L ∧
    F ends.R - F ends.L = (pval F ends.L + pval F ends.R)/2 * (ends.L 0 - ends.R 0) := by
  obtain ⟨hl,hr,hp,hq,_⟩ := endpoint_data h
  refine ⟨m_pos,ends.density,ends.compression,ends.entropy,
    mul_pos m_pos (sub_pos.mpr ends.entropy),?_⟩
  rw [hl,hr,hp,hq,m_sq]
  norm_num [ends,x,data,fst]

theorem stationary_flux (h : Matches ends F) :
    let vL := m * ends.L 0
    let vR := m * ends.R 0
    vL / ends.L 0 = m ∧ vR / ends.R 0 = m ∧
    m*vL + pval F ends.L = m*vR + pval F ends.R ∧
    m*(F ends.L + vL^2/2) + pval F ends.L*vL =
      m*(F ends.R + vR^2/2) + pval F ends.R*vR := by
  dsimp only
  obtain ⟨hl,hr,hp,hq,_⟩ := endpoint_data h
  refine ⟨mul_div_cancel_right₀ _ (ends.density.trans ends.compression).ne',
    mul_div_cancel_right₀ _ ends.density.ne',?_,?_⟩
  · rw [hp,hq,← mul_assoc,← mul_assoc,← sq,m_sq]
    norm_num [ends,x,data,fst]
  · rw [hl,hr,hp,hq,mul_pow,mul_pow,m_sq]
    simp only [ends,x,data,fst]
    ring

theorem heat_eq (h : Matches ends F) : heat ends m F = rate (F p) := by
  rw [heat, (endpoint_data h).2.1, corner_eq, rate]

theorem rate_injective : Function.Injective rate := by
  intro v w he
  exact sub_right_inj.mp (mul_left_cancel₀ m_pos.ne' he)

theorem rate_window (v : ℝ) :
    rate v ∈ Ioo (13*m) (69/5*m) ↔ v ∈ Ioo (30 - 4/5) 30 := by
  rw [mem_Ioo, mem_Ioo, rate, mul_comm 13 m, mul_comm (69/5) m,
    mul_lt_mul_left m_pos, mul_lt_mul_left m_pos]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem heat_transform (H : (Plane → ℝ) → Prop) (hl : x L ∈ S) (hr : x R ∈ S) :
    {q | ∃ F, H F ∧ Fits S F ∧ heat ends m F = q} =
      rate '' {u | ∃ F, H F ∧ Fits S F ∧ F p = u} := by
  ext q
  constructor
  · rintro ⟨F,hF,he,rfl⟩
    exact ⟨F p,⟨F,hF,he,rfl⟩,(heat_eq ⟨he _ hl,he _ hr⟩).symm⟩
  · rintro ⟨v,⟨F,hF,he,rfl⟩,rfl⟩
    exact ⟨F,hF,he,heat_eq ⟨he _ hl,he _ hr⟩⟩

theorem heats_image (hl : x L ∈ S) (hr : x R ∈ S) : heats S = rate '' values S :=
  heat_transform (Good cone) hl hr

theorem local_heats_eq_global (hs : S ⊆ measured) (hl : x L ∈ S) (hr : x R ∈ S) :
    localHeats S = heats S := by
  rw [heats_image hl hr,← local_eq_global hs]
  exact heat_transform Stable hl hr

theorem exact_heats : heats measured = Ioo (13*m) (69/5*m) := by
  rw [heats_image (S := measured) ⟨L,rfl⟩ ⟨R,rfl⟩,exact_values]
  ext q
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (rate_window v).mpr hv
  · intro hq
    have he : rate (43 - q/m) = q := by
      rw [rate,sub_sub_cancel,mul_div_cancel₀ _ m_pos.ne']
    exact ⟨_,(rate_window _).mp (he.symm ▸ hq),he⟩

theorem stable_heats : localHeats measured = Ioo (13*m) (69/5*m) :=
  (local_heats_eq_global Subset.rfl ⟨L,rfl⟩ ⟨R,rfl⟩).trans exact_heats

theorem trial_heat {i : Site} (hi : i ∈ probes) :
    rate (trial i).U ∈ heats (without i) \ heats measured := by
  obtain ⟨hl,hr⟩ := endpoints_kept hi
  rw [heats_image hl hr,exact_heats]
  obtain ⟨hu,hv⟩ := trial_separates hi
  rw [exact_values] at hv
  exact ⟨⟨_,hu,rfl⟩,fun h => hv ((rate_window _).mp h)⟩

theorem missing_heats (hs : S ⊆ measured) (hn : ¬ extra ⊆ S) :
    heats measured ⊂ heats (anchored S) := by
  rw [heats_image (S := measured) ⟨L,rfl⟩ ⟨R,rfl⟩,
    heats_image (S := anchored S) (Or.inl rfl) (Or.inr (Or.inl rfl))]
  have h := missing_values hs hn
  refine ⟨image_mono h.1, fun ht => h.2 ?_⟩
  intro v hv
  obtain ⟨w,hw,he⟩ := ht ⟨v,hv,rfl⟩
  exact rate_injective he ▸ hw

theorem local_heat_need_four (hs : S ⊆ measured) (h₃ : S.ncard ≤ 3) :
    localHeats measured ⊂ localHeats (anchored S) := by
  rw [local_heats_eq_global Subset.rfl ⟨L,rfl⟩ ⟨R,rfl⟩,
    local_heats_eq_global (anchored_subset hs) (Or.inl rfl) (Or.inr (Or.inl rfl))]
  exact missing_heats hs (too_few hs h₃)

theorem heats_eq_iff (hs : S ⊆ measured) :
    heats (anchored S) = heats measured ↔ extra ⊆ S := by
  constructor
  · intro h
    by_contra hn
    exact (missing_heats hs hn).2 h.subset
  · intro h
    rw [(complete_iff hs).mpr h]

theorem sharp_four :
    Good cone F0 ∧ Records F0 ∧ IsCompact measured ∧ measured ⊆ positive ∧
    p ∈ positive ∧ p ∉ measured ∧ measured.ncard = 6 ∧ extra.ncard = 4 ∧
    anchored extra = measured ∧ values extra = values measured ∧
    values measured = Ioo (30 - 4/5) 30 ∧ heats measured = Ioo (13*m) (69/5*m) ∧
    ∀ S ⊆ measured, S.ncard ≤ 3 →
      values measured ⊂ values (anchored S) ∧ heats measured ⊂ heats (anchored S) :=
  ⟨reference_good, reference_data, measured_compact, measured_positive,
    p_positive, p_unmeasured, measured_card, extra_card, anchored_extra, sufficient,
    exact_values, exact_heats,
    fun _ hs hk => ⟨need_four hs hk, missing_heats hs (too_few hs hk)⟩⟩

end Kasumi.Impact.Envelope.Four
#print axioms Kasumi.Impact.Envelope.Four.m_pos
#print axioms Kasumi.Impact.Envelope.Four.m_sq
#print axioms Kasumi.Impact.Envelope.Four.endpoint_data
#print axioms Kasumi.Impact.Envelope.Four.shock
#print axioms Kasumi.Impact.Envelope.Four.stationary_flux
#print axioms Kasumi.Impact.Envelope.Four.heat_eq
#print axioms Kasumi.Impact.Envelope.Four.rate_injective
#print axioms Kasumi.Impact.Envelope.Four.rate_window
#print axioms Kasumi.Impact.Envelope.Four.heat_transform
#print axioms Kasumi.Impact.Envelope.Four.heats_image
#print axioms Kasumi.Impact.Envelope.Four.local_heats_eq_global
#print axioms Kasumi.Impact.Envelope.Four.exact_heats
#print axioms Kasumi.Impact.Envelope.Four.stable_heats
#print axioms Kasumi.Impact.Envelope.Four.trial_heat
#print axioms Kasumi.Impact.Envelope.Four.missing_heats
#print axioms Kasumi.Impact.Envelope.Four.local_heat_need_four
#print axioms Kasumi.Impact.Envelope.Four.heats_eq_iff
#print axioms Kasumi.Impact.Envelope.Four.sharp_four
