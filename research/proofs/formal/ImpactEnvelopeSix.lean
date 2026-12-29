import ImpactEnvelopeSpan

/-! Two triples preserving the whole open interval, selected after observing the data. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {t u P T : ℝ}


theorem bracket_by_triples (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f)
    (hn : p ∉ S) (he : S.Nonempty) :
    ∃ L H : Finset Plane,
      ((↑L : Set Plane) ⊆ S ∧ L.card ≤ 3 ∧ Window t p f ↑L ⊆ Ioi (sInf (Window t p f S))) ∧
      ((↑H : Set Plane) ⊆ S ∧ H.card ≤ 3 ∧ Window t p f ↑H ⊆ Iio (sSup (Window t p f S))) := by
  have heq := window_span ht hs hf hn he
  have hp := heq.subset (window_member hf)
  obtain ⟨L,hL,hl,hx⟩ := triple_obstruction ht hs hf hn
    (show sInf (Window t p f S) ∉ Window t p f S from
      fun h => lt_irrefl _ (heq.subset h).1)
  obtain ⟨H,hH,hh,hy⟩ := triple_obstruction ht hs hf hn
    (show sSup (Window t p f S) ∉ Window t p f S from
      fun h => lt_irrefl _ (heq.subset h).2)
  refine ⟨L,H,⟨hL,hl,?_⟩,hH,hh,?_⟩
  · intro u hu
    have hc := window_convex ht L.finite_toSet.isCompact hf (fun h => hn (hL h))
    exact lt_of_not_ge fun h => hx (hc.ordConnected.out hu (window_member hf) ⟨h,hp.1.le⟩)
  · intro u hu
    have hc := window_convex ht H.finite_toSet.isCompact hf (fun h => hn (hH h))
    exact lt_of_not_ge fun h => hy (hc.ordConnected.out (window_member hf) hu ⟨hp.2.le,h⟩)

theorem six (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f) (hn : p ∉ S) :
    ∃ T : Finset Plane, (↑T : Set Plane) ⊆ S ∧ T.card ≤ 6 ∧
      Window t p f ↑T = Window t p f S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|he
  · exact ⟨∅,by simp⟩
  obtain ⟨L,H,⟨hL,hl,hx⟩,hH,hh,hy⟩ := bracket_by_triples ht hs hf hn he
  have hull : (↑(L ∪ H) : Set Plane) ⊆ S := by rw [Finset.coe_union]; exact union_subset hL hH
  refine ⟨L ∪ H,hull,(Finset.card_union_le _ _).trans (Nat.add_le_add hl hh),
    Subset.antisymm ?_ (window_anti hull)⟩
  rw [Finset.coe_union]
  intro u hu
  exact (window_span ht hs hf hn he).superset
    ⟨hx (window_anti subset_union_left hu),hy (window_anti subset_union_right hu)⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.bracket_by_triples
#print axioms Kasumi.Impact.Envelope.six
