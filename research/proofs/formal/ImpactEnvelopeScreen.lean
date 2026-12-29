import ImpactEnvelopeRange

/-! Two additional strict comparisons at a single query, with no curvature bound. The catalogue may be any compact set of positive volumes. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {x : Plane} {F G : Plane → ℝ} {S : Set Plane} {u p q : ℝ}

def AboveFloor (x : Plane) (p q : ℝ) (F : Plane → ℝ) :=
  Stable F ∧ p < pval F x ∧ q < tval F x

def tilt (x : Plane) (p q : ℝ) (F : Plane → ℝ) (y : Plane) :=
  F y + p*(y 0-x 0) + q*(x 1-y 1)

theorem floor_direct (hs : S ⊆ positive) (hx : x ∈ positive) (hn : x ∉ S)
    (h : AboveFloor x p q G) (he : Fits F G S) :
    Above x F S (G x) ∧ Direct x (tilt x p q F) S (G x) := by
  refine ⟨(sampled_bounds positive_convex hs hx hn h.1 he).1,
    pval G x-p,tval G x-q,sub_pos.mpr h.2.1,sub_pos.mpr h.2.2,?_⟩
  intro y hy
  have hu := strict_support positive_convex h.1 hx (hs hy) (fun e => hn (e.symm ▸ hy))
  rw [tangent_plane,(he y hy).eq_of_nhds] at hu
  rw [slope_apply,PiLp.sub_apply,PiLp.sub_apply,tilt]
  linarith

theorem floor_reach (hc : IsCompact S) (hf : Compatible cone F S) (hn : x ∉ S)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : Above x F S u) (hu : Upper x (tilt x p q F) S u) :
    ∃ G, Good cone G ∧ AboveFloor x p q G ∧ Fits F G S ∧ G x = u := by
  have ht : ContinuousOn (tilt x p q F) S := by
    have := compatible_cont hf
    unfold tilt
    fun_prop
  obtain ⟨P,T,hP,hT,h⟩ := (direct_iff hc ht).mpr hu
  have he : ∀ y ∈ S, tangent F y x < u ∧ u + slope (P+p) (T+q) (y-x) < F y := by
    intro y hy
    have hb := h y hy
    rw [slope_apply,PiLp.sub_apply,PiLp.sub_apply,tilt] at hb
    refine ⟨ha y hy,?_⟩
    rw [slope_apply,PiLp.sub_apply,PiLp.sub_apply]
    linarith
  obtain ⟨G,hG,hf',hg,hd⟩ := extra_jet cone_open cone_convex hc hf hn
    ((slope_mem (P+p) (T+q)).mpr ⟨add_pos_of_pos_of_nonneg hP hp,add_pos_of_pos_of_nonneg hT hq⟩) he
  refine ⟨G,hG,⟨fun y _ => hG y,?_,?_⟩,hf',hg⟩ <;>
    simp [pval,tval,hd,slope_apply,fst,snd,hP,hT]

theorem floor_iff (hc : IsCompact S) (hf : Compatible cone F S) (hn : x ∉ S)
    (hs : S ⊆ positive) (hx : x ∈ positive) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∃ G, AboveFloor x p q G ∧ Fits F G S ∧ G x = u) ↔
      Above x F S u ∧ Upper x (tilt x p q F) S u := by
  constructor
  · rintro ⟨G,hG,he,rfl⟩
    obtain ⟨hb,hu⟩ := floor_direct hs hx hn hG he
    exact ⟨hb,direct_bound hu⟩
  rintro ⟨ha,hu⟩
  obtain ⟨G,_,hG,hf',he⟩ := floor_reach hc hf hn hp hq ha hu
  exact ⟨G,hG,hf',he⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.floor_direct
#print axioms Kasumi.Impact.Envelope.floor_reach
#print axioms Kasumi.Impact.Envelope.floor_iff
