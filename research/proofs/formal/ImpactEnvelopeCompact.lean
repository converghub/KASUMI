import ImpactEnvelopeBarrier

/-! Exact extension of local laws on a compact (possibly disconnected) set with constrained gradient. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}

variable {S C : Set E}


open Classical in
def splice (C : Set E) (δ : ℝ) (f g : E → ℝ) (x : E) :=
  if x ∈ C then mix δ f g x else g x

theorem splice_good (hk : Convex ℝ K) (hC : IsClosed C)
    (hf : ∀ x ∈ C, GoodAt K f x) (hg : Good K g)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x ∈ frontier C, f x + δ < g x) :
    Good K (splice C δ f g) := by
  intro x
  by_cases hi : x ∈ interior C
  · apply local_congr (mix_good hk hδ (hf x (interior_subset hi)) (hg x))
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    exact if_pos hy
  by_cases hx : x ∈ C
  · have he := mix_right hδ (hf x hx).smooth.continuousAt (hg x).smooth.continuousAt
      (hb x ⟨subset_closure hx,hi⟩)
    apply local_congr (hg x)
    filter_upwards [he] with y hy
    unfold splice
    split_ifs
    · exact hy
    · rfl
  · apply local_congr (hg x)
    filter_upwards [hC.isOpen_compl.mem_nhds (show x ∈ Cᶜ from hx)] with y hy
    exact if_neg hy

theorem splice_exact (hf : ∀ x ∈ C, GoodAt K f x) (hg : Good K g) (hp : p ∈ interior C)
    {δ : ℝ} (hδ : 0 < δ) (hl : g p + δ < f p) :
    splice C δ f g =ᶠ[𝓝 p] f := by
  have he := mix_left hδ (hf p (interior_subset hp)).smooth.continuousAt
    (hg p).smooth.continuousAt hl
  filter_upwards [mem_interior_iff_mem_nhds.mp hp,he] with y hy h
  exact (if_pos hy).trans h

theorem compact_extension [ProperSpace E] (ho : IsOpen K) (hk : Convex ℝ K)
    (hc : IsCompact S) (hn : S.Nonempty) (h : Compatible K f S) :
    ∃ F, Good K F ∧ ∀ x ∈ S, F =ᶠ[𝓝 x] f := by
  obtain ⟨C,hC,hi,hf,ht⟩ := collar hc h
  by_cases h0 : frontier C = ∅
  · have e := (isClopen_iff_frontier_eq_empty.mpr h0).eq_univ
      (hn.mono (hi.trans interior_subset))
    exact ⟨f,fun x => hf x (e.symm ▸ mem_univ x),fun _ _ => EventuallyEq.rfl⟩
  have hB : IsCompact (frontier C) :=
    hC.of_isClosed_subset isClosed_frontier hC.isClosed.frontier_subset
  have hF : ContinuousOn f C :=
    fun x hx => (hf x hx).smooth.continuousAt.continuousWithinAt
  have hs := hF.mono (hi.trans interior_subset)
  obtain ⟨g,hg,hL,hU⟩ := barrier ho hk hc hs hB (nonempty_iff_ne_empty.mpr h0)
    (fun _ hx => hf _ (hC.isClosed.frontier_subset hx)) ht
  have cg := good_continuous hg
  obtain ⟨a,ha,hA⟩ := uniform_gap hc cg.continuousOn hs hL
  obtain ⟨b,hb,hH⟩ := uniform_gap hB (hF.mono hC.isClosed.frontier_subset) cg.continuousOn hU
  have hδ := lt_min ha hb
  exact ⟨splice C (min a b) f g, splice_good hk hC.isClosed hf hg hδ
    (fun x hx => lt_of_le_of_lt (add_le_add le_rfl (min_le_right _ _)) (hH x hx)),
    fun x hx => splice_exact hf hg (hi hx) hδ
      (lt_of_le_of_lt (add_le_add le_rfl (min_le_left _ _)) (hA x hx))⟩

theorem compatible_of_matches (hf : Good K f) (he : ∀ x ∈ S, f =ᶠ[𝓝 x] g) :
    Compatible K g S := by
  constructor
  · intro x hx
    filter_upwards [(he x hx).symm.eventuallyEq_nhds] with y hy
    exact local_congr (hf y) hy
  · intro x hx y hy hne
    rw [←tangent_congr (he x hx),←(he y hy).eq_of_nhds]
    exact strict_support convex_univ (fun z _ => hf z) (mem_univ _) (mem_univ _) hne

theorem compact_iff [ProperSpace E] (ho : IsOpen K) (hk : Convex ℝ K)
    (hc : IsCompact S) (hn : S.Nonempty) :
    (∃ F, Good K F ∧ ∀ x ∈ S, F =ᶠ[𝓝 x] f) ↔ Compatible K f S :=
  ⟨fun ⟨_,hF,he⟩ => compatible_of_matches hF he, compact_extension ho hk hc hn⟩

theorem neighborhood_iff [ProperSpace E] (ho : IsOpen K) (hk : Convex ℝ K)
    (hc : IsCompact S) (hn : S.Nonempty) :
    (∃ F, Good K F ∧ ∃ U : Set E, IsOpen U ∧ S ⊆ U ∧ EqOn F f U) ↔
      Compatible K f S := by
  rw [←compact_iff ho hk hc hn]
  constructor
  · rintro ⟨F,hF,U,hU,hs,h⟩
    exact ⟨F,hF,fun x hx => (eventually_mem_set.mpr (hU.mem_nhds (hs hx))).mono
      (fun y hy => h hy)⟩
  · rintro ⟨F,hF,h⟩
    refine ⟨F,hF,interior {x | F x = f x},isOpen_interior,?_,fun _ hx => interior_subset (s := {x | F x = f x}) hx⟩
    exact fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.splice_good
#print axioms Kasumi.Impact.Envelope.splice_exact
#print axioms Kasumi.Impact.Envelope.compact_extension
#print axioms Kasumi.Impact.Envelope.compatible_of_matches
#print axioms Kasumi.Impact.Envelope.compact_iff
#print axioms Kasumi.Impact.Envelope.neighborhood_iff
