import ImpactEnvelopeSlack

/-! The exact region of uncertainty is open, convex and supported by triples. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {t u P T : ℝ}


theorem window_member (hf : BoundedLaw t f) : f p ∈ Window t p f S :=
  ⟨f,hf,fun _ _ => EventuallyEq.rfl,rfl⟩

theorem window_anti {U : Set Plane} (h : U ⊆ S) :
    Window t p f S ⊆ Window t p f U := by
  rintro _ ⟨F,hF,he,rfl⟩
  exact ⟨F,hF,fun x hx => he x (h hx),rfl⟩

theorem window_ack (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f) (hn : p ∉ S) :
    u ∈ Window t p f S ↔
      ∃ r : Quote, 0 < r.1 ∧ 0 < r.2 ∧ ∀ x ∈ S, 0 < slack t p u f x r := by
  rw [window_iff ht hs hf hn]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨(a,b),ha,hb,fun x hx => (slack_pos x _).mpr (h x hx)⟩
  · rintro ⟨r,ha,hb,h⟩
    exact ⟨_,_,ha,hb,fun x hx => (slack_pos x r).mp (h x hx)⟩

theorem window_convex (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f) (hn : p ∉ S) :
    Convex ℝ (Window t p f S) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨r,hr,ht',hrm⟩ := (window_ack ht hs hf hn).mp hu
  obtain ⟨s,hs',hv',hsm⟩ := (window_ack ht hs hf hn).mp hv
  have add_pos' {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : 0 < a*c+b*d := by
    rcases ha.eq_or_lt with rfl|hx
    · simp [show b = 1 by linarith,hd]
    exact add_pos_of_pos_of_nonneg (mul_pos hx hc) (mul_nonneg hb hd.le)
  refine (window_ack ht hs hf hn).mpr
    ⟨a • r + b • s,add_pos' hr hs',add_pos' ht' hv',?_⟩
  intro x hx
  exact lt_of_lt_of_le (add_pos' (hrm x hx) (hsm x hx)) (slack_mix ht.le ha hb hab x r s v)

theorem window_open (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f) (hn : p ∉ S) :
    IsOpen (Window t p f S) := by
  apply Metric.isOpen_iff.mpr
  intro u hu
  obtain ⟨r,hr,hh,h⟩ := (window_ack ht hs hf hn).mp hu
  obtain ⟨δ,hδ,hb⟩ := hs.exists_forall_le' (slack_data hf r).continuousOn h
  refine ⟨δ,hδ,fun v hv => (window_ack ht hs hf hn).mpr ⟨r,hr,hh,?_⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hv
  intro x hx
  have hm := hb x hx
  rw [slack,le_min_iff] at hm
  rw [slack,lt_min_iff]
  constructor <;> linarith

theorem triple_obstruction (ht : 0 < t) (hs : IsCompact S)
    (hf : BoundedLaw t f) (hn : p ∉ S) (hu : u ∉ Window t p f S) :
    ∃ T : Finset Plane, (↑T : Set Plane) ⊆ S ∧ T.card ≤ 3 ∧ u ∉ Window t p f ↑T := by
  classical
  letI := isCompact_iff_compactSpace.mp hs
  by_contra! H
  apply hu
  let c : S → Quote → ℝ := fun x => slack t p u f x
  have hh := compact_helly (r := c) (fun r => (slack_data hf r).comp continuous_subtype_val)
    (fun i => slack_cont i) (fun δ i => slack_convex ht.le δ i)
  rw [window_ack ht hs hf hn]
  suffices ∃ r : Quote, 0 < r.1 ∧ 0 < r.2 ∧ ∀ x, 0 < c x r by
    obtain ⟨r,hr,he,h⟩ := this
    exact ⟨r,hr,he,fun x hx => h ⟨x,hx⟩⟩
  apply hh.mpr
  intro x
  let T := Finset.univ.image fun i => (x i).val
  have hT : (↑T : Set Plane) ⊆ S := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show y ∈ T from hy)
    exact (x i).property
  have h3 : T.card ≤ 3 :=
    (Finset.card_image_le).trans (by simp)
  obtain ⟨r,hr,he,h⟩ := (window_ack ht T.finite_toSet.isCompact hf
    (fun h => hn (hT h))).mp (H T hT h3)
  exact ⟨r,hr,he,fun i => h _ (Finset.mem_image_of_mem (fun j => (x j).val)
    (Finset.mem_univ i))⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.window_member
#print axioms Kasumi.Impact.Envelope.window_anti
#print axioms Kasumi.Impact.Envelope.window_ack
#print axioms Kasumi.Impact.Envelope.window_convex
#print axioms Kasumi.Impact.Envelope.window_open
#print axioms Kasumi.Impact.Envelope.triple_obstruction
