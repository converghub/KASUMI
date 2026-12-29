import ImpactSixShock

/-! Exactly three probes are necessary on each side of the window. The two
shock germs can be supplied without charge, and the other six still matter. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Six
open Set Site

variable {S : Set Plane} {i : Site}

theorem required_by (hs : S ⊆ measured) {I : Set ℝ}
    (h : values S ⊆ I) (hi : i ∈ probes) (hout : (trial i).U ∉ I) : x i ∈ S := by
  by_contra hn
  have hsub : S ⊆ without i := by
    intro y hy
    refine ⟨hs hy,?_⟩
    rintro (rfl : y = x i)
    exact hn hy
  exact hout (h (values_subset hsub (trial_separates hi).1))

theorem lower_exact_iff (hs : S ⊆ measured) :
    values S ⊆ Ioi 500 ↔ x A₁ ∈ S ∧ x A₂ ∈ S ∧ x A₃ ∈ S := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    all_goals exact required_by hs h (by simp [probes]) (by norm_num [trial,tilt,candidate])
  · rintro ⟨h₁,h₂,h₃⟩ u hu
    obtain ⟨a,b,_,_,h⟩ := (values_iff hs).mp hu
    have hn : 0 ≤ penalty 1 a b 20 2 := by unfold penalty; positivity
    exact lt_of_le_of_lt (le_add_of_nonneg_right hn) (lower_bound (h _ h₁) (h _ h₂) (h _ h₃))

theorem upper_exact_iff (hs : S ⊆ measured) :
    values S ⊆ Iio 501 ↔ x B₁ ∈ S ∧ x B₂ ∈ S ∧ x B₃ ∈ S := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    all_goals exact required_by hs h (by simp [probes]) (by norm_num [trial,tilt,candidate])
  · rintro ⟨h₁,h₂,h₃⟩ u hu
    obtain ⟨a,b,_,_,h⟩ := (values_iff hs).mp hu
    have hn : 0 ≤ penalty 1 a b 20 2 := by unfold penalty; positivity
    exact lt_of_le_of_lt (le_add_of_nonneg_right hn) (upper_bound (h _ h₁) (h _ h₂) (h _ h₃))

theorem trial_heat (hi : i ∈ probes) :
    rate (trial i).U ∈ heats (without i) \ heats measured := by
  obtain ⟨hl,hr⟩ := endpoints_kept hi
  rw [heats_image hl hr,exact_heats]
  exact ⟨⟨_,(trial_separates hi).1,rfl⟩,fun h => (trial_properties hi).2.2 ((rate_window _).mp h)⟩

theorem omission (hi : i ∈ probes) :
    ∃ F, BoundedLaw 1 F ∧ Fits F0 F (without i) ∧ Matches ends F ∧
      F p = (trial i).U ∧ fderiv ℝ F p = slope (trial i).P (trial i).T ∧
      F p ∉ values measured ∧ heat ends m F ∉ heats measured := by
  obtain ⟨F,hF,he,hu,hg⟩ := trial_jet hi
  obtain ⟨hl,hr⟩ := endpoints_kept hi
  have hm : Matches ends F := ⟨he _ hl,he _ hr⟩
  refine ⟨F,hF,he,hm,hu,hg,?_⟩
  rw [heat_eq hm,hu]
  exact ⟨(trial_separates hi).2,(trial_heat hi).2⟩

theorem missing_heats (hs : S ⊆ measured) (hn : ¬ extra ⊆ S) :
    heats measured ⊂ heats (anchored S) := by
  rw [heats_image (S := measured) ⟨L,rfl⟩ ⟨R,rfl⟩,
    heats_image (S := anchored S) (Or.inl rfl) (Or.inr (Or.inl rfl))]
  exact rate_injective.image_strictMono (missing_values hs hn)

theorem heats_eq_iff (hs : S ⊆ measured) :
    heats (anchored S) = heats measured ↔ extra ⊆ S := by
  rw [heats_image (S := measured) ⟨L,rfl⟩ ⟨R,rfl⟩,
    heats_image (S := anchored S) (Or.inl rfl) (Or.inr (Or.inl rfl)),
    rate_injective.image_injective.eq_iff,anchored_eq_iff hs]

theorem unique_heat_six (hs : S ⊆ measured) :
    (S.ncard ≤ 6 ∧ heats (anchored S) = heats measured) ↔ S = extra := by
  rw [heats_eq_iff hs,←values_eq_iff hs,unique_six hs]

theorem window_eq_iff (hs : S ⊆ measured) :
    Window 1 p F0 S = Window 1 p F0 measured ↔ extra ⊆ S :=
  values_eq_iff hs

theorem sharp_six :
    BoundedLaw 1 F0 ∧ Reads data F0 ∧ IsCompact measured ∧ measured ⊆ positive ∧
    p ∈ positive ∧ p ∉ measured ∧ measured.ncard = 8 ∧ extra.ncard = 6 ∧
    anchored extra = measured ∧ Window 1 p F0 extra = Window 1 p F0 measured ∧
    Window 1 p F0 measured = Ioo 500 501 ∧ heats measured = Ioo (31*m) (32*m) ∧
    ∀ S ⊆ measured, S.ncard ≤ 5 →
      Window 1 p F0 measured ⊂ Window 1 p F0 (anchored S) ∧
      heats measured ⊂ heats (anchored S) :=
  ⟨reference_bounded,reference_data,measured_compact,measured_positive,
    p_positive,p_unmeasured,measured_card,extra_card,anchored_extra,sufficient,
    exact_values,exact_heats,
    fun _ hs hk => ⟨need_six hs hk,missing_heats hs (too_few hs hk)⟩⟩

end Kasumi.Impact.Envelope.Six
#print axioms Kasumi.Impact.Envelope.Six.required_by
#print axioms Kasumi.Impact.Envelope.Six.lower_exact_iff
#print axioms Kasumi.Impact.Envelope.Six.upper_exact_iff
#print axioms Kasumi.Impact.Envelope.Six.trial_heat
#print axioms Kasumi.Impact.Envelope.Six.omission
#print axioms Kasumi.Impact.Envelope.Six.missing_heats
#print axioms Kasumi.Impact.Envelope.Six.heats_eq_iff
#print axioms Kasumi.Impact.Envelope.Six.unique_heat_six
#print axioms Kasumi.Impact.Envelope.Six.window_eq_iff
#print axioms Kasumi.Impact.Envelope.Six.sharp_six
