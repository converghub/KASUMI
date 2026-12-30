import ImpactEnvelopeDeconvolve

/-! Exact global extension with a two-sided Hessian constraint and an independent open convex gradient range. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f g : E → ℝ} {p q : E} {S : Set E} {t : ℝ}


omit [FiniteDimensional ℝ E] in
theorem tight_congr (h : TightAt t K f p) (e : g =ᶠ[𝓝 p] f) : TightAt t K g p := by
  refine ⟨local_congr h.1 e,fun x v s he hv => ?_⟩
  subst p
  have hh : (fun a => g (line x v a)) =ᶠ[𝓝 s] (fun a => f (line x v a)) :=
    e.comp_tendsto (line_cont x v).continuousAt
  rw [hh.deriv.deriv_eq]
  exact h.2 x v s rfl hv

theorem tight_necessary (ht : 0 < t) (hg : ∀ p, TightAt t K g p)
    (he : ∀ p ∈ S, g =ᶠ[𝓝 p] f) : TightData t K f S := by
  constructor
  · intro x hx
    filter_upwards [(he _ hx).symm.eventuallyEq_nhds] with z hz
    exact tight_congr (hg z) hz
  · intro x hx y hy hn
    rw [Gap,←tangent_congr (he x hx),←(he _ hx).fderiv_eq,
      ←(he _ hy).fderiv_eq,←(he _ hy).eq_of_nhds]
    exact strict_gap ht hg hn

theorem prox_undo (ht : 0 < t) (hg : Good K g) (h : InverseData t K f g S) :
    ∀ p ∈ S, proxEnvelope t g =ᶠ[𝓝 p] f := by
  intro p hp
  filter_upwards [(h p hp).2] with y hy
  have he : proxShift t g (proxShift (-t) f y) = y := by
    simp only [proxShift,proxGrad] at hy ⊢
    rw [hy.2,neg_smul]
    abel
  have hh := prox_envelope_eq ht hg (proxShift (-t) f y)
  rw [he,proxLift,hy.1,proxGrad,hy.2,proxLift,proxGrad] at hh
  linarith

theorem tight_extension (ho : IsOpen K) (hk : Convex ℝ K) (ht : 0 < t)
    (hc : IsCompact S) (hn : S.Nonempty) (h : TightData t K f S) :
    ∃ F, (∀ p, TightAt t K F p) ∧ ∀ p ∈ S, F =ᶠ[𝓝 p] f := by
  obtain ⟨g,hg,hd⟩ := inverse_global ho hk ht hc hn h
  exact ⟨_,prox_envelope_tight ht hg,prox_undo ht hg hd⟩

theorem tight_criterion (ho : IsOpen K) (hk : Convex ℝ K) (ht : 0 < t)
    (hc : IsCompact S) (hn : S.Nonempty) :
    (∃ F, (∀ p, TightAt t K F p) ∧ ∃ U, IsOpen U ∧ S ⊆ U ∧ EqOn F f U) ↔
      TightData t K f S := by
  constructor
  · rintro ⟨F,hF,U,hU,hs,h⟩
    exact tight_necessary ht hF (fun p hp =>
      (eventually_mem_set.mpr (hU.mem_nhds (hs hp))).mono (fun _ hy => h hy))
  · intro h
    obtain ⟨F,hF,he⟩ := tight_extension ho hk ht hc hn h
    exact ⟨F,hF,interior {x | F x = f x},isOpen_interior,
      fun _ hp => mem_interior_iff_mem_nhds.mpr (he _ hp),
      fun _ hx => interior_subset (s := {x | F x = f x}) hx⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.tight_congr
#print axioms Kasumi.Impact.Envelope.tight_necessary
#print axioms Kasumi.Impact.Envelope.prox_undo
#print axioms Kasumi.Impact.Envelope.tight_extension
#print axioms Kasumi.Impact.Envelope.tight_criterion
