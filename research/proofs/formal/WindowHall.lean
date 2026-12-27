import WindowEnvelope

/-! A missing pressure within the enclosing interval separates a Hall test into
two smaller ones whose available pressure labels are disjoint. -/
namespace Kasumi.Window
open Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {a b : ι → ℚ} {p : κ → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem disjoint_sides (s : Finset ι) (x : ℝ) :
    Disjoint ((s.filter fun r => (b r:ℝ)<x).biUnion (eligible a b p))
      ((s.filter fun r => x<(a r:ℝ)).biUnion (eligible a b p)) := by
  apply disjoint_left.mpr
  intro k hk ht
  obtain ⟨r,hr,hs⟩ := mem_biUnion.mp hk
  obtain ⟨q,hq,hu⟩ := mem_biUnion.mp ht
  have hl : p k < x := (admit_iff.mp hs).2.trans_lt (mem_filter.mp hr).2
  exact (not_lt.mpr ((mem_filter.mp hq).2.le.trans (admit_iff.mp hu).1)) hl

omit [DecidableEq ι] in
theorem all_sets (hw : ∀ r, a r ≤ b r) (h : Enough a b p) (s : Finset ι) :
    #s ≤ #(s.biUnion (eligible a b p)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi,hl⟩ := exists_min_image s a hn
      obtain ⟨j,hj,hu⟩ := exists_max_image s b hn
      by_cases hv : pointSet p (a i) (b j) ⊆ s.biUnion (eligible a b p)
      · have hs : s ⊆ blockSet a b (a i) (b j) := fun r hr =>
          mem_filter.mpr ⟨mem_univ _,hl r hr,hu r hr⟩
        exact (card_le_card hs).trans ((h i j ((hw i).trans (hu i hi))).trans (card_le_card hv))
      obtain ⟨k,hk,hm⟩ := not_subset.mp hv
      obtain ⟨hw₁,hw₂,ha⟩ := split_at_point hi hj (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2 hm
      let S := s.filter fun r => (b r:ℝ)<p k
      let T := s.filter fun r => p k<(a r:ℝ)
      have hs : s ⊆ S ∪ T := by
        intro r hr
        rcases ha r hr with hx|hx
        · exact mem_union_left _ (mem_filter.mpr ⟨hr,hx⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hr,hx⟩)
      let E := eligible a b p
      have hst : S.biUnion E ∪ T.biUnion E ⊆ s.biUnion E :=
        union_subset (biUnion_subset_biUnion_of_subset_left E hw₁.1)
          (biUnion_subset_biUnion_of_subset_left E hw₂.1)
      calc
        _ ≤ #(S ∪ T) := card_le_card hs
        _ ≤ #S + #T := card_union_le S T
        _ ≤ #(S.biUnion E) + #(T.biUnion E) := Nat.add_le_add (ih S hw₁) (ih T hw₂)
        _ = #(S.biUnion E ∪ T.biUnion E) := (card_union_of_disjoint (disjoint_sides s (p k))).symm
        _ ≤ _ := card_le_card hst
    · simp [not_nonempty_iff_eq_empty.mp hn]

omit [DecidableEq ι] [DecidableEq κ] in
theorem interval_hall (hw : ∀ r, a r ≤ b r) :
    Enough a b p ↔ ∃ f : ι → κ, Function.Injective f ∧
      ∀ r, (a r:ℝ) ≤ p (f r) ∧ p (f r) ≤ b r := by
  classical
  have e := all_card_le_biUnion_card_iff_existsInjective' (eligible a b p)
  simp only [admit_iff] at e
  exact Iff.trans ⟨all_sets hw,necessary⟩ e

end Kasumi.Window
#print axioms Kasumi.Window.disjoint_sides
#print axioms Kasumi.Window.all_sets
#print axioms Kasumi.Window.interval_hall
