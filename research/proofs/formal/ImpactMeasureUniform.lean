import ImpactMeasureTube

/-! A simultaneous two-sided interval of admissible variations. No margin off the compact set is needed. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

variable [FiniteDimensional ℝ E]

theorem tube_hess (hc : IsCompact D)
    (hf : ∀ p ∈ D, TightAt t K f p) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ D ×ˢ Metric.sphere (0 : E) 1,
      0 < d2 f x.1 x.2 + a*d2 g x.1 x.2 ∧
      t*(d2 f x.1 x.2 + a*d2 g x.1 x.2) < 1 := by
  apply uniform_test (hc.prod (isCompact_sphere _ _))
  rintro ⟨x,v⟩ ⟨hx,hv⟩
  have hn : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
  have hd := direction (hf x hx) (show v ≠ 0 from norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero))
  rw [hn,one_pow] at hd
  let B := fun z : ℝ × E × E => d2 f z.2.1 z.2.2 + z.1*d2 g z.2.1 z.2.2
  have h : ContinuousAt B (0,x,v) :=
    ((d2_cont (v := v) (hf x hx).1.smooth).comp (f := Prod.snd) (x := ((0:ℝ),x,v)) continuousAt_snd).add
      (continuousAt_fst.mul ((d2_cont (p := x) (v := v) hg.contDiffAt).comp (f := Prod.snd) (x := ((0:ℝ),x,v)) continuousAt_snd))
  exact (h.eventually (lt_mem_nhds (by simpa [B] using hd.1))).and
    ((continuousAt_const.mul h).eventually (gt_mem_nhds (by simpa [B] using hd.2)))

theorem perturb (hK : IsOpen K) (hf : ∀ p ∈ D, TightAt t K f p)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ D) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ D, TightAt t K (vary f g a) p := by
  have H (p) (h : p ∈ tsupport g) := hf p (hs h)
  filter_upwards [tube_grad hK hc H hg,tube_hess hc H hg] with a ha hb
  intro p hp
  by_cases h : p ∈ tsupport g
  · refine unit_check (smooth_var (hf p hp).1.smooth hg.contDiffAt a) (ha p h) ?_
    intro v hv
    rw [hess (hf p hp).1.smooth hg.contDiffAt]
    exact hb (p,v) ⟨h,by simpa [Metric.mem_sphere] using hv⟩
  · apply tight_congr (hf p hp)
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp h] with x hx
    simp [vary, hx]

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.tube_hess
#print axioms Kasumi.Impact.Envelope.Observation.perturb
