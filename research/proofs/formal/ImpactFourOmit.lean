import ImpactFourValue

/-! Omitting A, B or C raises the upper bound. Omitting D lowers the lower bound.
The same reference germs at every retained site are imposed in every case. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Four
open Set Site

structure Trial where
  U : ℝ
  P : ℝ
  T : ℝ

def trial : Site → Trial
  | A => ⟨601/20, 101/10, 19/10⟩
  | B => ⟨601/20, 98/10, 19/10⟩
  | C => ⟨601/20, 101/10, 22/10⟩
  | _ => ⟨291/10, 10, 2⟩

def without (i : Site) := measured \ {x i}

variable {i : Site} {S : Set Plane}

theorem trial_tests (hi : i ∈ probes) (j : Site) (hne : j ≠ i) :
    Tests j (trial i).U (trial i).P (trial i).T := by
  rcases hi with (rfl|rfl|rfl|rfl) <;> cases j <;> first
    | exact (hne rfl).elim
    | norm_num [Tests, trial, g, x, data, p, slope_apply, PiLp.sub_apply, fst, snd]

theorem trial_jet (hi : i ∈ probes) :
    ∃ F, Good cone F ∧ Fits (without i) F ∧ F p = (trial i).U ∧
      fderiv ℝ F p = slope (trial i).P (trial i).T := by
  apply prescribe_on (fun _ h => h.1)
  · rw [slope_mem]
    rcases hi with (rfl|rfl|rfl|rfl) <;> norm_num [trial]
  · intro j hj
    exact trial_tests hi j (fun he => hj.2 (congrArg x he))

theorem trial_separates (hi : i ∈ probes) :
    (trial i).U ∈ values (without i) \ values measured := by
  obtain ⟨F,hF,he,hu,_⟩ := trial_jet hi
  refine ⟨⟨F,hF,he,hu⟩,?_⟩
  rw [exact_values]
  rcases hi with (rfl|rfl|rfl|rfl) <;> norm_num [trial]

theorem endpoints_kept (hi : i ∈ probes) : x L ∈ without i ∧ x R ∈ without i := by
  have hl : L ≠ i := by rintro rfl; simp [probes] at hi
  have hr : R ≠ i := by rintro rfl; simp [probes] at hi
  exact ⟨⟨⟨L,rfl⟩,x_injective.ne hl⟩,⟨⟨R,rfl⟩,x_injective.ne hr⟩⟩

theorem missing (hs : S ⊆ measured) (hn : ¬ extra ⊆ S) :
    ∃ i ∈ probes, anchored S ⊆ without i := by
  obtain ⟨y,⟨i,hi,rfl⟩,hy⟩ := Set.not_subset.mp hn
  obtain ⟨hl,hr⟩ := endpoints_kept hi
  refine ⟨i,hi,insert_subset hl (insert_subset hr ?_)⟩
  intro z hz
  refine ⟨hs hz,?_⟩
  rintro (rfl : z = x i)
  exact hy hz

theorem missing_values (hs : S ⊆ measured) (hn : ¬ extra ⊆ S) :
    values measured ⊂ values (anchored S) := by
  obtain ⟨i,hi,hsub⟩ := missing hs hn
  obtain ⟨h₁,h₂⟩ := trial_separates hi
  exact ⟨values_subset (anchored_subset hs), fun h => h₂ (h (values_subset hsub h₁))⟩

theorem complete_iff (hs : S ⊆ measured) :
    anchored S = measured ↔ extra ⊆ S := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨i,_,hsub⟩ := missing hs hn
    rw [h] at hsub
    exact (hsub (show x i ∈ measured from ⟨i,rfl⟩)).2 rfl
  · intro h
    apply Subset.antisymm (anchored_subset hs)
    rw [← anchored_extra]
    exact insert_subset_insert (insert_subset_insert h)

theorem values_eq_iff (hs : S ⊆ measured) :
    values (anchored S) = values measured ↔ extra ⊆ S := by
  constructor
  · intro h
    by_contra hn
    exact (missing_values hs hn).2 h.subset
  · intro h
    rw [(complete_iff hs).mpr h]

theorem sample_eq_iff (hs : S ⊆ measured) :
    localValues measured = localValues S ↔ extra ⊆ S := by
  rw [local_eq_global Subset.rfl,local_eq_global hs]
  constructor
  · intro h
    by_contra hn
    have hsub : S ⊆ anchored S := fun _ hy => Or.inr (Or.inr hy)
    exact (missing_values hs hn).2 ((values_subset hsub).trans h.symm.subset)
  · intro hx
    exact Subset.antisymm (values_subset hs) ((values_subset hx).trans sufficient.subset)

theorem unique_four (T : Finset Plane) :
    ((↑T : Set Plane) ⊆ measured ∧ T.card ≤ 4 ∧ localValues measured = localValues T) ↔
      (↑T : Set Plane) = extra := by
  constructor
  · rintro ⟨hs,hk,he⟩
    have h := (sample_eq_iff hs).mp he
    exact (Set.eq_of_subset_of_ncard_le h (by rw [extra_card,ncard_coe_Finset]; exact hk)).symm
  · intro he
    have hs := he.subset.trans extra_subset
    exact ⟨hs,by rw [← ncard_coe_Finset,he,extra_card],(sample_eq_iff hs).mpr he.symm.subset⟩

theorem too_few (hs : S ⊆ measured) (h₃ : S.ncard ≤ 3) : ¬ extra ⊆ S := by
  intro hx
  have h := (ncard_le_ncard hx (measured_finite.subset hs)).trans h₃
  rw [extra_card] at h
  exact (by decide : ¬ (4 : ℕ) ≤ 3) h

theorem need_four (hs : S ⊆ measured) (h₃ : S.ncard ≤ 3) :
    values measured ⊂ values (anchored S) :=
  missing_values hs (too_few hs h₃)

theorem local_need_four (hs : S ⊆ measured) (h₃ : S.ncard ≤ 3) :
    localValues measured ⊂ localValues (anchored S) := by
  rw [local_eq_global Subset.rfl,local_eq_global (anchored_subset hs)]
  exact need_four hs h₃

theorem need_four_unanchored (hs : S ⊆ measured) (h₃ : S.ncard ≤ 3) :
    values measured ⊂ values S := by
  have h := need_four hs h₃
  have hsub : S ⊆ anchored S := fun _ hy => Or.inr (Or.inr hy)
  exact ⟨values_subset hs,fun he => h.2 ((values_subset hsub).trans he)⟩

end Kasumi.Impact.Envelope.Four
#print axioms Kasumi.Impact.Envelope.Four.trial_tests
#print axioms Kasumi.Impact.Envelope.Four.trial_jet
#print axioms Kasumi.Impact.Envelope.Four.trial_separates
#print axioms Kasumi.Impact.Envelope.Four.endpoints_kept
#print axioms Kasumi.Impact.Envelope.Four.missing
#print axioms Kasumi.Impact.Envelope.Four.missing_values
#print axioms Kasumi.Impact.Envelope.Four.complete_iff
#print axioms Kasumi.Impact.Envelope.Four.values_eq_iff
#print axioms Kasumi.Impact.Envelope.Four.sample_eq_iff
#print axioms Kasumi.Impact.Envelope.Four.unique_four
#print axioms Kasumi.Impact.Envelope.Four.too_few
#print axioms Kasumi.Impact.Envelope.Four.need_four
#print axioms Kasumi.Impact.Envelope.Four.local_need_four
#print axioms Kasumi.Impact.Envelope.Four.need_four_unanchored
