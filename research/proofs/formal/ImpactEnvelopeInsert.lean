import ImpactEnvelopeTransform

/-! One additional prescribed jet compatible with a continuum of bounded-curvature measurements. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f g : E → ℝ} {p q : E} {S : Set E} {t : ℝ}


theorem inverse_replace (h : InverseData t K f g S)
    (hd : TightData t K f S) {G : E → ℝ} (hG : Good K G)
    (hm : ∀ y ∈ proxShift (-t) f '' S, G =ᶠ[𝓝 y] g) : InverseData t K f G S := by
  intro x hx
  have hc := (prox_smooth_shift (hd.1 x hx).self_of_nhds.1.smooth (-t)).continuousAt
  have h' := hm _ (mem_image_of_mem _ hx)
  refine ⟨Eventually.of_forall hG,?_⟩
  filter_upwards [hc.eventually h'.eventuallyEq_nhds,(h x hx).2] with y hy he
  exact ⟨hy.eq_of_nhds.trans he.1,hy.fderiv_eq.trans he.2⟩

theorem insert_capped (ho : IsOpen K) (hk : Convex ℝ K) (ht : 0 < t)
    (hs : IsCompact S) (hf : ∀ x, TightAt t K f x) {u : ℝ} {L : Dual E} (hL : L ∈ K)
    (h : ∀ x ∈ S, tangent f x p + t/2 * ‖L-fderiv ℝ f x‖^2 < u ∧
      u + L (x-p) + t/2 * ‖fderiv ℝ f x-L‖^2 < f x) :
    ∃ G, (∀ x, TightAt t K G x) ∧ (∀ x ∈ S, G =ᶠ[𝓝 x] f) ∧
      G p = u ∧ fderiv ℝ G p = L := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · obtain ⟨g,hg,he,hd⟩ := jet ho (offset t p L) (cost t u L) hL
    exact ⟨_,prox_envelope_tight ht hg,by simp,restore_jet ht hg he hd⟩
  have hd : TightData t K f S := tight_necessary ht hf (fun _ _ => EventuallyEq.rfl)
  obtain ⟨g,hg,hI⟩ := inverse_global ho hk ht hs hn hd
  let A := proxShift (-t) f '' S
  have hc : IsCompact A := hs.image_of_continuousOn fun x _ =>
    (prox_smooth_shift (hf x).1.smooth (-t)).continuousAt.continuousWithinAt
  have hb : ∀ y ∈ A, tangent g y (offset t p L) < cost t u L ∧
      cost t u L + L (y-offset t p L) < g y := by
    rintro _ ⟨x,hx,rfl⟩
    have he := (hI _ hx).2.self_of_nhds
    rw [tangent,he.1,he.2]
    exact ⟨offset_gap.mpr (h x hx).1,offset_gap.mpr (h x hx).2⟩
  have hne : offset t p L ∉ A := by
    intro he
    have ht' := hb _ he
    simp only [tangent,sub_self,map_zero,add_zero] at ht'
    exact (not_lt.mpr ht'.1.le) ht'.2
  obtain ⟨G,hG,hm,he,hg'⟩ := extra_jet ho hk hc
    (compatible_of_matches hg (fun _ _ => EventuallyEq.rfl)) hne hL hb
  exact ⟨_,prox_envelope_tight ht hG,prox_undo ht hG (inverse_replace hI hd hG hm),
    restore_jet ht hG he hg'⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.inverse_replace
#print axioms Kasumi.Impact.Envelope.insert_capped
