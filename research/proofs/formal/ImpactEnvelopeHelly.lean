import ImpactEnvelopeUniform

/-! A compact open-inequality version of Helly for two positive prices. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


variable {ι : Type*} {r : ι → Quote → ℝ}

theorem list_three (I : Finset ι) (hn : I.Nonempty) (hc : I.card ≤ 3) :
    ∃ x : Fin 3 → ι, ∀ i ∈ I, ∃ j, x j = i := by
  obtain ⟨i,hi⟩ := hn
  letI : Nonempty I := ⟨⟨i,hi⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin 3) by simpa using hc)
  refine ⟨fun j => (Function.invFun e j).val, fun l hl => ?_⟩
  obtain ⟨j,h⟩ := Function.invFun_surjective e.injective (⟨l,hl⟩ : I)
  exact ⟨j,congrArg Subtype.val h⟩

theorem clipped_helly [Nonempty ι] {δ : ℝ}
    (hr : ∀ i, Convex ℝ {p | δ ≤ r i p})
    (h : ∀ x : Fin 3 → ι, ∃ p ∈ prices δ, ∀ i, δ < r (x i) p)
    (t : Finset ι) : (prices δ ∩ ⋂ i ∈ t, {p | δ ≤ r i p}).Nonempty := by
  let V := fun i => prices δ ∩ {p | δ ≤ r i p}
  have cv (i : ι) : Convex ℝ (V i) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).inter (hr i)
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  obtain ⟨p,hp,_⟩ := h (fun _ => j)
  by_cases ht : t.Nonempty
  · have hv : (⋂ i ∈ t, V i).Nonempty := by
      apply Convex.helly_theorem' (fun i _ => cv i)
      intro I _ hc
      rw [Module.finrank_prod, Module.finrank_self] at hc
      by_cases he : I.Nonempty
      · obtain ⟨x,hx⟩ := list_three I he hc
        obtain ⟨q,hq,he'⟩ := h x
        refine ⟨q,mem_iInter₂.mpr fun i hi => ⟨hq,?_⟩⟩
        obtain ⟨l,hl⟩ := hx i hi
        exact hl ▸ (he' l).le
      · exact ⟨p, mem_iInter₂.mpr fun i hi => (he ⟨i,hi⟩).elim⟩
    obtain ⟨i,hi⟩ := ht
    obtain ⟨q,hq⟩ := hv
    exact ⟨q,(mem_iInter₂.mp hq i hi).1,
      mem_iInter₂.mpr fun k hk => (mem_iInter₂.mp hq k hk).2⟩
  exact ⟨p,hp,mem_iInter₂.mpr fun i hi => (ht ⟨i,hi⟩).elim⟩

variable [TopologicalSpace ι] [CompactSpace ι]

theorem compact_helly (hr : ∀ p, Continuous (fun i => r i p))
    (hc : ∀ i, Continuous (r i)) (hv : ∀ δ i, Convex ℝ {p | δ ≤ r i p}) :
    (∃ p : Quote, 0 < p.1 ∧ 0 < p.2 ∧ ∀ i, 0 < r i p) ↔
    ∀ x : Fin 3 → ι, ∃ p : Quote, 0 < p.1 ∧ 0 < p.2 ∧ ∀ i, 0 < r (x i) p := by
  constructor
  · rintro ⟨p,hp,ht,h⟩ x
    exact ⟨p,hp,ht,fun j => h (x j)⟩
  intro H
  by_cases h : Nonempty ι
  · obtain ⟨δ,hδ,he⟩ := triple_margin hr H
    have hb : IsCompact (prices δ) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨p,hp,he'⟩ := hb.inter_iInter_nonempty (fun i => {p | δ ≤ r i p})
      (fun i => isClosed_le continuous_const (hc i)) (clipped_helly (hv δ) he)
    exact ⟨p, hδ.trans_le hp.1.1,hδ.trans_le hp.2.1,
      fun i => hδ.trans_le (mem_iInter.mp he' i)⟩
  · exact ⟨(1,1),one_pos,one_pos,fun i => (h ⟨i⟩).elim⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.list_three
#print axioms Kasumi.Impact.Envelope.clipped_helly
#print axioms Kasumi.Impact.Envelope.compact_helly
