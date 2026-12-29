import ImpactEnvelopeRetreat

/-! One local inverse law on a neighborhood of every shifted observation. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f g : E → ℝ} {p q : E} {S : Set E} {t : ℝ}


def InverseData (t : ℝ) (K : Set (Dual E)) (f g : E → ℝ) (S : Set E) :=
  ∀ p ∈ S, Germ K g (proxShift (-t) f p) ∧
    ∀ᶠ y in 𝓝 p, g (proxShift (-t) f y) = proxLift (-t) f y ∧
      fderiv ℝ g (proxShift (-t) f y) = fderiv ℝ f y

theorem inverse_near (ht : 0 < t) (hc : IsCompact S) (h : TightData t K f S) :
    ∃ g, InverseData t K f g S := by
  obtain ⟨V,hV,hs,hin⟩ := retreat_neighborhood hc h
  let r := Function.invFunOn (proxShift (-t) f) V
  let G := proxLift (-t) f ∘ r
  refine ⟨G,fun p hp => ?_⟩
  have hT := h.1 p hp
  have H := hT.self_of_nhds
  obtain ⟨A,hA⟩ := prox_strict_equiv H.1.smooth (prox_backward_regular H)
  have hl : ∀ᶠ y in 𝓝 p, r (proxShift (-t) f y) = y :=
    (eventually_mem_set.mpr (hV.mem_nhds (hs hp))).mono
      (fun _ hy => hin.leftInvOn_invFunOn hy)
  have hm : ∀ᶠ y in 𝓝 p,
      ContDiffAt ℝ (⊤ : ℕ∞) G (proxShift (-t) f y) ∧
      fderiv ℝ G (proxShift (-t) f y) = fderiv ℝ f y := by
    filter_upwards [hT,hl.eventually_nhds] with y hy he
    exact prox_transport hy.1.smooth (prox_backward_regular hy) he
  constructor
  · unfold Germ
    rw [←hA.map_nhds_eq_of_equiv,eventually_map]
    filter_upwards [hT,hm,hm.eventually_nhds] with y hy hout hev
    exact prox_transport_good hy.1 (prox_backward_regular hy)
      (fun _ hv => prox_backward_lower ht hy hv) hout.1 (hev.mono fun _ hz => hz.2)
  · filter_upwards [hl,hm] with y he hy
    exact ⟨congrArg (proxLift (-t) f) he,hy.2⟩

theorem retreat_compatible (h : TightData t K f S) (hG : InverseData t K f g S) :
    Compatible K g (proxShift (-t) f '' S) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (hG x hx).1
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
    have he := (hG _ hx).2.self_of_nhds
    rw [tangent,he.1,he.2,(hG _ hy).2.self_of_nhds.1]
    exact shifted_gap (h.2 x hx y hy (fun he => hne (congrArg _ he)))

theorem inverse_global (ho : IsOpen K) (hk : Convex ℝ K) (ht : 0 < t)
    (hc : IsCompact S) (hn : S.Nonempty) (h : TightData t K f S) :
    ∃ G, Good K G ∧ InverseData t K f G S := by
  obtain ⟨g,hg⟩ := inverse_near ht hc h
  have con (p : E) (hp : p ∈ S) : ContinuousAt (proxShift (-t) f) p :=
    (prox_smooth_shift (h.1 _ hp).self_of_nhds.1.smooth _).continuousAt
  have hi := hc.image_of_continuousOn
    (show ContinuousOn (proxShift (-t) f) S from fun p hp => (con p hp).continuousWithinAt)
  obtain ⟨G,hG,he⟩ := compact_extension ho hk hi (hn.image _) (retreat_compatible h hg)
  refine ⟨G,hG,fun p hp => ⟨Eventually.of_forall hG,?_⟩⟩
  have hn' := he _ (mem_image_of_mem _ hp)
  filter_upwards [(hg _ hp).2,(con _ hp).eventually hn'.eventuallyEq_nhds] with y hy hE
  exact ⟨hE.eq_of_nhds.trans hy.1,hE.fderiv_eq.trans hy.2⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.inverse_near
#print axioms Kasumi.Impact.Envelope.retreat_compatible
#print axioms Kasumi.Impact.Envelope.inverse_global
