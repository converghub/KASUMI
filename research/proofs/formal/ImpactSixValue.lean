import ImpactSixTest
import ImpactEnvelopeLens

/-! A single fixed reference law supplies every retained germ. Both interval
endpoints are excluded, and the six extra sites are the unique minimal choice. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Six
open Set Site

theorem reference_exists : ∃ F, BoundedLaw 1 F ∧ Reads data F := by
  letI : Nonempty Site := ⟨L⟩
  exact tight_table one_pos compatible

def F0 := reference_exists.choose

theorem reference_bounded : BoundedLaw 1 F0 := reference_exists.choose_spec.1

theorem reference_data : Reads data F0 := reference_exists.choose_spec.2

def values (S : Set Plane) := Window 1 p F0 S

variable {S W : Set Plane} {i : Site} {u P T : ℝ}

theorem values_subset (hs : S ⊆ W) : values W ⊆ values S := by
  rintro v ⟨F,hF,he,rfl⟩
  exact ⟨F,hF,fun y hy => he y (hs hy),rfl⟩

theorem values_iff (hs : S ⊆ measured) :
    u ∈ values S ↔ ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, x i ∈ S → Tests i u P T := by
  rw [values,window_iff one_pos (measured_finite.subset hs).isCompact reference_bounded
    (fun h => p_unmeasured (hs h))]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨a,b,ha,hb,fun i hi => (tests_iff reference_data i).mp (h _ hi)⟩
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨a,b,ha,hb,fun y hy => ?_⟩
    obtain ⟨i,rfl⟩ := hs hy
    exact (tests_iff reference_data i).mpr (h i hy)

theorem probe_bound (hu : u ∈ values extra) : u ∈ Ioo 500 501 := by
  obtain ⟨a,b,_,_,h⟩ := (values_iff extra_subset).mp hu
  exact forced (fun i hi => h i ⟨i,hi,rfl⟩)

theorem exact_values : values measured = Ioo 500 501 := by
  ext u
  constructor
  · exact fun hu => probe_bound (values_subset extra_subset hu)
  · intro hu
    exact (values_iff Subset.rfl).mpr ⟨20,2,by norm_num,by norm_num,fun i _ => interior_tests hu i⟩

theorem sufficient : values extra = values measured := by
  apply Subset.antisymm _ (values_subset extra_subset)
  rw [exact_values]
  exact fun _ hu => probe_bound hu

theorem trial_jet (hi : i ∈ probes) :
    ∃ F, BoundedLaw 1 F ∧ Fits F0 F (without i) ∧ F p = (trial i).U ∧
      fderiv ℝ F p = slope (trial i).P (trial i).T := by
  obtain ⟨hp,ht,_⟩ := trial_properties hi
  apply insert_capped cone_open cone_convex one_pos
    (measured_finite.diff (t := {x i})).isCompact reference_bounded
    ((slope_mem _ _).mpr ⟨hp,ht⟩)
  exact fun y hy => (allows_iff y).mp (trial_allows reference_data hi y hy)

theorem trial_separates (hi : i ∈ probes) :
    (trial i).U ∈ values (without i) \ values measured := by
  obtain ⟨F,hF,he,hu,_⟩ := trial_jet hi
  rw [exact_values]
  exact ⟨⟨F,hF,he,hu⟩,(trial_properties hi).2.2⟩

theorem missing_values (hs : S ⊆ measured) (hn : ¬ extra ⊆ S) :
    values measured ⊂ values (anchored S) := by
  obtain ⟨i,hi,hsub⟩ := missing hs hn
  obtain ⟨hu,hv⟩ := trial_separates hi
  exact ⟨values_subset (anchored_subset hs),fun h => hv (h (values_subset hsub hu))⟩

theorem values_eq_iff (hs : S ⊆ measured) :
    values S = values measured ↔ extra ⊆ S := by
  constructor
  · intro he
    by_contra hn
    exact (missing_values hs hn).2 ((values_subset subset_anchored).trans he.subset)
  · intro hx
    exact Subset.antisymm ((values_subset hx).trans sufficient.subset) (values_subset hs)

theorem anchored_eq_iff (hs : S ⊆ measured) :
    values (anchored S) = values measured ↔ extra ⊆ S := by
  constructor
  · intro he
    by_contra hn
    exact (missing_values hs hn).2 he.subset
  · intro hx
    rw [(complete_iff hs).mpr hx]

theorem unique_six (hs : S ⊆ measured) :
    (S.ncard ≤ 6 ∧ values S = values measured) ↔ S = extra := by
  constructor
  · rintro ⟨hk,he⟩
    have hn := (values_eq_iff hs).mp he
    exact (eq_of_subset_of_ncard_le hn (by rw [extra_card]; exact hk)
      (measured_finite.subset hs)).symm
  · rintro rfl
    exact ⟨extra_card.le,sufficient⟩

theorem need_six (hs : S ⊆ measured) (hk : S.ncard ≤ 5) :
    values measured ⊂ values (anchored S) :=
  missing_values hs (too_few hs hk)

end Kasumi.Impact.Envelope.Six
#print axioms Kasumi.Impact.Envelope.Six.reference_exists
#print axioms Kasumi.Impact.Envelope.Six.reference_bounded
#print axioms Kasumi.Impact.Envelope.Six.reference_data
#print axioms Kasumi.Impact.Envelope.Six.values_subset
#print axioms Kasumi.Impact.Envelope.Six.values_iff
#print axioms Kasumi.Impact.Envelope.Six.probe_bound
#print axioms Kasumi.Impact.Envelope.Six.exact_values
#print axioms Kasumi.Impact.Envelope.Six.sufficient
#print axioms Kasumi.Impact.Envelope.Six.trial_jet
#print axioms Kasumi.Impact.Envelope.Six.trial_separates
#print axioms Kasumi.Impact.Envelope.Six.missing_values
#print axioms Kasumi.Impact.Envelope.Six.values_eq_iff
#print axioms Kasumi.Impact.Envelope.Six.anchored_eq_iff
#print axioms Kasumi.Impact.Envelope.Six.unique_six
#print axioms Kasumi.Impact.Envelope.Six.need_six
