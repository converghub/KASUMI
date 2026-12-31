import ImpactEnvelopeFinite

/-! Uniform comparison near a compact set. Near the diagonal use positive curvature on a ball. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}

variable {S C : Set E}


def Compatible (K : Set (Dual E)) (f : E → ℝ) (S : Set E) :=
  (∀ x ∈ S, Germ K f x) ∧
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → tangent f x y < f y

def safe (K : Set (Dual E)) (f : E → ℝ) : Set (E × E) :=
  {z | GoodAt K f z.1 ∧ GoodAt K f z.2 ∧ (z.1 ≠ z.2 → tangent f z.1 z.2 < f z.2)}

theorem tangent_at {x y : E} (h : GoodAt K f x) :
    ContinuousAt (fun z : E × E => tangent f z.1 z.2) (x,y) := by
  have ev : Continuous (fun z : Dual E × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have d : ContinuousAt (fderiv ℝ f) x :=
    (h.smooth.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact (h.smooth.continuousAt.comp continuousAt_fst).add
    (ev.continuousAt.comp ((d.comp continuousAt_fst).prodMk_nhds
      (continuousAt_snd.sub continuousAt_fst)))

theorem safe_diag (h : Germ K f p) : safe K f ∈ 𝓝 (p,p) := by
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp h
  have ev := (eventually_mem_set.mpr (Metric.ball_mem_nhds p hr))
  change ∀ᶠ z in 𝓝 (p,p), z ∈ safe K f
  filter_upwards [ev.prod_nhds ev] with z hz
  exact ⟨hB hz.1,hB hz.2,fun hne =>
    strict_support (convex_ball p r) (fun _ hy => hB hy) hz.1 hz.2 hne⟩

theorem safe_pairs (h : Compatible K f S) : S ×ˢ S ⊆ interior (safe K f) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x ∈ S at hx
  change y ∈ S at hy
  rw [mem_interior_iff_mem_nhds]
  by_cases he : x = y
  · subst y
    exact safe_diag (h.1 _ hx)
  have ht := tangent_at (y := y) (h.1 _ hx).self_of_nhds
  have hf : ContinuousAt (fun z : E × E => f z.2) (x,y) :=
    (h.1 _ hy).self_of_nhds.smooth.continuousAt.comp continuousAt_snd
  change ∀ᶠ z in 𝓝 (x,y), z ∈ safe K f
  filter_upwards [(h.1 _ hx).prod_nhds (h.1 _ hy), ht.eventually_lt hf (h.2 _ hx _ hy he)]
    with z hz hlt
  exact ⟨hz.1,hz.2,fun _ => hlt⟩

theorem collar [ProperSpace E] (hc : IsCompact S) (h : Compatible K f S) :
    ∃ C : Set E, IsCompact C ∧ S ⊆ interior C ∧
      (∀ x ∈ C, GoodAt K f x) ∧
      ∀ x ∈ frontier C, ∀ y ∈ S, tangent f x y < f y := by
  obtain ⟨u,v,hu,hv,hs,ht,hp⟩ :=
    generalized_tube_lemma hc hc isOpen_interior (safe_pairs h)
  obtain ⟨r,hr,hC⟩ := hc.exists_cthickening_subset_open (hu.inter hv)
    (subset_inter hs ht)
  have hi : S ⊆ interior (Metric.cthickening r S) :=
    (Metric.self_subset_thickening hr S).trans
      (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  refine ⟨_,hc.cthickening,hi,fun x hx => ?_,fun x hx y hy => ?_⟩
  · exact (show (x,x) ∈ safe K f from interior_subset
      (hp ⟨(hC hx).1,(hC hx).2⟩)).1
  · have hm : x ∈ Metric.cthickening r S := by
      have z := hx.1
      rwa [hc.cthickening.isClosed.closure_eq] at z
    have hn : x ≠ y := fun e => hx.2 (e.symm ▸ hi hy)
    exact (show (x,y) ∈ safe K f from interior_subset (hp ⟨(hC hm).1,ht hy⟩)).2.2 hn

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.tangent_at
#print axioms Kasumi.Impact.Envelope.safe_diag
#print axioms Kasumi.Impact.Envelope.safe_pairs
#print axioms Kasumi.Impact.Envelope.collar
