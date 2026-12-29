import ImpactEnvelopeSafe

/-! A stable separator on two disjoint compact sets. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}

variable {S C : Set E}


omit [InnerProductSpace ℝ E] in
theorem uniform_gap (hc : IsCompact S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (h : ∀ z ∈ S, f z < g z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, f z + δ < g z := by
  obtain ⟨a,ha,hh⟩ := hc.exists_forall_le' (hg.sub hf) (a := 0)
    (fun z hz => sub_pos.mpr (h z hz))
  exact ⟨a/2,half_pos ha, fun z hz => by linarith [show a ≤ g z-f z from hh z hz]⟩

omit [InnerProductSpace ℝ E] in
theorem uniform_tilt (hc : IsCompact S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (h : ∀ z ∈ S, f z < g z) (p : E) {b : ℝ} (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a ≤ b ∧ ∀ z ∈ S, f z + a + a * dist z p < g z := by
  have c : ContinuousOn (fun z => (g z - f z)/(1 + dist z p)) S :=
    (hg.sub hf).div (by fun_prop) fun z _ => ne_of_gt (by positivity)
  obtain ⟨d,hd,hh⟩ := hc.exists_forall_le' c (a := 0)
    (fun z hz => div_pos (sub_pos.mpr (h z hz)) (by positivity))
  refine ⟨min b (d/2),by positivity,min_le_left _ _,fun z hz => ?_⟩
  have hn := (min_le_right b (d/2)).trans_lt (half_lt_self hd)
  have hl : min b (d/2) < (g z - f z)/(1 + dist z p) := hn.trans_le (hh z hz)
  linarith [(lt_div_iff₀ (show 0 < 1+dist z p by positivity)).mp hl]

theorem peak (ho : IsOpen K) (hc : IsCompact S) (hf : ContinuousOn f S)
    (hp : GoodAt K f p) (ht : ∀ z ∈ S, tangent f p z < f z) :
    ∃ g, Good K g ∧ (∀ z ∈ S, g z < f z) ∧ f p < g p := by
  obtain ⟨b, hb, hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp.gradient)
  obtain ⟨a,ha,hab,hs⟩ := uniform_tilt hc (tangent_cont f p).continuousOn hf ht p hb
  let k := fun z => f z + a
  have H : fderiv ℝ k p = fderiv ℝ f p :=
    ((differentiable hp).hasFDerivAt.add_const a).fderiv
  refine ⟨cap k p a 1, cap_good ha one_pos (by
    rw [H]
    exact (Metric.closedBall_subset_closedBall hab).trans hk),fun z hz => ?_, ?_⟩
  · apply (cap_away ha one_pos).trans_lt
    rw [tangent, H]
    change f p + a + _ + _ < f z
    have h := hs z hz
    rw [tangent] at h
    linarith
  · rw [cap_center k p a one_pos]
    change f p < f p + a - _
    linarith

theorem good_continuous (hg : Good K g) : Continuous g :=
  continuous_iff_continuousAt.mpr fun y => (hg y).smooth.continuousAt

theorem combine_peaks {ι : Type*} (hc : IsCompact S) (hf : ContinuousOn f S)
    (hk : Convex ℝ K) (P : ι → E → ℝ) (hp : ∀ i, Good K (P i))
    (hs : ∀ i, ∀ z ∈ S, P i z < f z) (t : Finset ι) (hn : t.Nonempty) :
    ∃ g, Good K g ∧ (∀ z ∈ S, g z < f z) ∧ ∀ i ∈ t, ∀ x, P i x ≤ g x := by
  induction hn using Finset.Nonempty.cons_induction with
  | singleton i =>
    refine ⟨P i,hp i,hs i,fun j hj x => ?_⟩
    rw [Finset.mem_singleton.mp hj]
  | cons i t hi _ ih =>
    obtain ⟨g,hg,hbelow,habove⟩ := ih
    have hm : ContinuousOn (fun z => max (P i z) (g z)) S :=
      ((good_continuous (hp i)).max (good_continuous hg)).continuousOn
    obtain ⟨δ,hδ,hgap⟩ := uniform_gap hc hm hf (fun z hz => max_lt (hs i z hz) (hbelow z hz))
    refine ⟨mix δ (P i) g, fun p => mix_good hk hδ (hp i p) (hg p),
      fun z hz => (join_bounds hδ _ _).2.trans_lt (hgap z hz),fun j hj x => ?_⟩
    apply le_trans _ (join_bounds hδ _ _).1
    rcases Finset.mem_cons.mp hj with rfl | h
    · exact le_max_left _ _
    · exact (habove j h x).trans (le_max_right _ _)

theorem barrier (ho : IsOpen K) (hk : Convex ℝ K)
    (hc : IsCompact S) (hf : ContinuousOn f S)
    (hb : IsCompact C) (hn : C.Nonempty) (hp : ∀ p ∈ C, GoodAt K f p)
    (ht : ∀ p ∈ C, ∀ z ∈ S, tangent f p z < f z) :
    ∃ g, Good K g ∧ (∀ z ∈ S, g z < f z) ∧ ∀ z ∈ C, f z < g z := by
  choose P H L U using fun i : C => peak ho hc hf (hp i i.property) (ht i i.property)
  let V := fun p (h : p ∈ C) => {z | f z < P ⟨p,h⟩ z}
  have hv (p : E) (h : p ∈ C) : V p h ∈ 𝓝 p :=
    (hp p h).smooth.continuousAt.eventually_lt
      (H ⟨p,h⟩ p).smooth.continuousAt (U ⟨p,h⟩)
  obtain ⟨t,hcov⟩ := hb.elim_nhds_subcover' V hv
  have ne : t.Nonempty := by
    obtain ⟨p, hp'⟩ := hn
    obtain ⟨i,hmem,_⟩ := mem_iUnion₂.mp (hcov hp')
    exact ⟨i,hmem⟩
  obtain ⟨g,Hg,leq,hdom⟩ := combine_peaks hc hf hk P H L t ne
  refine ⟨g,Hg,leq,fun z hz => ?_⟩
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hcov hz)
  exact (show f z < P i z from hz').trans_le (hdom i hi z)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.uniform_gap
#print axioms Kasumi.Impact.Envelope.uniform_tilt
#print axioms Kasumi.Impact.Envelope.peak
#print axioms Kasumi.Impact.Envelope.good_continuous
#print axioms Kasumi.Impact.Envelope.combine_peaks
#print axioms Kasumi.Impact.Envelope.barrier
