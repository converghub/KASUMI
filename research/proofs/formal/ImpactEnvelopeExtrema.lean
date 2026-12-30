import ImpactEnvelopeRecovery

/-! Extremizers of the two observation bounds on a compact set. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {u : ℝ}


theorem lower_source (p : Plane) (hc : IsCompact S) (hne : S.Nonempty)
    (hf : Compatible cone f S) :
    ∃ y ∈ S, ∀ x ∈ S, tangent f x p ≤ tangent f y p := by
  have h : ContinuousOn (fun x => tangent f x p) S := by
    intro x hx
    exact ((tangent_at (y := p) (hf.1 _ hx).self_of_nhds).comp (f := fun z => (z,p))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn hne h
  exact ⟨y,hy,fun _ hx => hm hx⟩

def cuts (p : Plane) (f : Plane → ℝ) (S : Set Plane) :=
  {a | ∃ x : Fin 3 → Plane, (∀ j, x j ∈ S) ∧ ∃ w, Covers p x w ∧ average f x w = a}

theorem upper_iff : Upper p f S u ↔ ∀ a ∈ cuts p f S, u < a := by
  constructor
  · rintro h _ ⟨x,hx,w,hw,rfl⟩
    exact h x hx w hw
  · exact fun h x hx w hw => h _ ⟨x,hx,w,hw,rfl⟩

theorem increase (hc : IsCompact S) (hf : ContinuousOn f S)
    (h : Upper p f S u) : ∃ v, u < v ∧ Upper p f S v := by
  obtain ⟨P,T,hP,hT,he⟩ := (direct_iff hc hf).mpr h
  have hh : ContinuousOn (fun y => u + slope P T (y-p)) S :=
    (continuous_const.add ((slope P T).continuous.comp
      (continuous_id.sub continuous_const))).continuousOn
  obtain ⟨a,ha,hm⟩ := uniform_gap hc hh hf he
  refine ⟨u+a,lt_add_of_pos_right _ ha,direct_bound ⟨P,T,hP,hT,fun x hx => ?_⟩⟩
  have h' := hm x hx
  linarith

theorem cuts_bdd (p : Plane) (hc : IsCompact S) (hf : ContinuousOn f S) :
    BddBelow (cuts p f S) := by
  let g := fun x => f x - slope 1 1 (x-p)
  have hg : ContinuousOn g S :=
    hf.sub ((slope 1 1).continuous.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨a,ha⟩ := hc.bddBelow_image hg
  have hu : Direct p f S (a-1) := by
    refine ⟨1,1,one_pos,one_pos,fun x hx => ?_⟩
    have h : a ≤ f x - slope 1 1 (x-p) := ha ⟨x,hx,rfl⟩
    linarith
  exact ⟨a-1,fun _ h => ((upper_iff.mp (direct_bound hu)) _ h).le⟩

theorem least_cut (hc : IsCompact S) (hf : ContinuousOn f S)
    (hn : (cuts p f S).Nonempty) :
    IsLeast (cuts p f S) (sInf (cuts p f S)) := by
  have h {a : ℝ} (h : a ∈ cuts p f S) := csInf_le (cuts_bdd p hc hf) h
  refine ⟨?_,fun _ hx => h hx⟩
  by_contra he
  have H : Upper p f S (sInf (cuts p f S)) := upper_iff.mpr
    (fun x hx => (h hx).lt_of_ne fun e => he (e.symm ▸ hx))
  obtain ⟨v,hv,hU⟩ := increase hc hf H
  exact (not_le.mpr hv) (le_csInf hn fun a ha => (upper_iff.mp hU a ha).le)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.lower_source
#print axioms Kasumi.Impact.Envelope.upper_iff
#print axioms Kasumi.Impact.Envelope.increase
#print axioms Kasumi.Impact.Envelope.cuts_bdd
#print axioms Kasumi.Impact.Envelope.least_cut
