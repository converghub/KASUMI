import ImpactMeasureJet

/-! Uniform strictness along any compactly supported smooth direction, including thin support. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}


theorem uniform_test {X : Type*} [TopologicalSpace X] {C : Set X} (hc : IsCompact C)
    {P : ℝ → X → Prop} (h : ∀ x ∈ C, ∀ᶠ z : ℝ × X in 𝓝 (0,x), P z.1 z.2) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ C, P a x := by
  have hs : {(0 : ℝ)} ×ˢ C ⊆ interior {z : ℝ × X | P z.1 z.2} := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    change a = 0 at ha
    subst a
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨u,v,hu,_,h0,hC,hp⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior hs
  filter_upwards [hu.mem_nhds (h0 (mem_singleton (0 : ℝ)))] with a ha
  intro x hx
  exact show (a,x) ∈ {z : ℝ × X | P z.1 z.2} from interior_subset (hp ⟨ha,hC hx⟩)

theorem d2_cont (hf : ContDiffAt ℝ (⊤ : ℕ∞) f p) {v : E} :
    ContinuousAt (fun x : E × E => d2 f x.1 x.2) (p,v) := by
  have h : ContinuousAt (fun z : E × E => fderiv ℝ (fderiv ℝ f) z.1) (p,v) :=
    ((smooth_D hf).fderiv_right (m := 0) (by norm_num)).continuousAt.comp continuousAt_fst
  have ev : Continuous (fun z : (E →L[ℝ] Dual E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have ev' : Continuous (fun z : Dual E × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have d : ContinuousAt (fun z : E × E => fderiv ℝ (fderiv ℝ f) z.1 z.2) (p,v) :=
    ev.continuousAt.comp (h.prodMk_nhds continuousAt_snd)
  exact ev'.continuousAt.comp (d.prodMk_nhds continuousAt_snd)

theorem tube_grad (hK : IsOpen K) (hc : IsCompact D)
    (hf : ∀ p ∈ D, TightAt t K f p) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ D, fderiv ℝ (vary f g a) p ∈ K := by
  have ht : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ D, fderiv ℝ f p + a • fderiv ℝ g p ∈ K := by
    apply uniform_test hc
    intro x hx
    have h : ContinuousAt (fun z : ℝ × E =>
        fderiv ℝ f z.2 + z.1 • fderiv ℝ g z.2) (0,x) :=
      ((smooth_D (hf x hx).1.smooth).continuousAt.comp continuousAt_snd).add
        (continuousAt_fst.smul ((smooth_D hg.contDiffAt).continuousAt.comp continuousAt_snd))
    exact h.eventually (hK.eventually_mem (by simpa using (hf x hx).1.gradient))
  filter_upwards [ht] with a ha
  intro x hx
  rw [grad ((hf x hx).1.smooth.differentiableAt (by norm_num))
    (hg.differentiable (by norm_num) x)]
  exact ha x hx

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.uniform_test
#print axioms Kasumi.Impact.Envelope.Observation.d2_cont
#print axioms Kasumi.Impact.Envelope.Observation.tube_grad
