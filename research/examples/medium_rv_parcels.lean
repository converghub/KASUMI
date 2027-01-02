import medium_rv_parcels_path
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A common turn time suffices for a single crossing in the integral over
material labels. The individual zero times need not coincide. Integrability
at the turn and endpoint provides a time-independent majorant. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Set Filter MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s T g : ℝ}

theorem strict_integral (hμ : μ ≠ 0) {f k : X → ℝ}
    (hf : Integrable f μ) (hk : Integrable k μ) (h : ∀ᵐ x ∂μ, f x < k x) :
    (∫ x, f x ∂μ) < ∫ x, k x ∂μ := by
  haveI := ae_neBot.mpr hμ
  have hl : f ≤ᵐ[μ] k := h.mono fun _ hx => hx.le
  refine lt_of_le_of_ne (integral_mono_ae hf hk hl) fun he => ?_
  obtain ⟨x,hx,hx'⟩ := (h.and ((integral_eq_iff_of_ae_le hf hk hl).mp he)).exists
  exact hx.ne hx'

theorem integrated_profile (hμ : μ ≠ 0) (b : ℝ → X → ℝ)
    (h : ∀ᵐ x ∂μ, Profile s T (fun t => b t x))
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (b t) μ)
    (hs : Integrable (b s) μ) (hT : Integrable (b T) μ) :
    Profile s T (fun t => ∫ x, b t x ∂μ) := by
  haveI := ae_neBot.mpr hμ
  obtain ⟨x,hx⟩ := h.exists
  have hb (t) (ht : t ∈ Icc 0 T) : ∀ᵐ y ∂μ, ‖b t y‖ ≤ (b s - b T) y :=
    h.mono fun _ hy => profile_bound hy ht
  have hi (t) (ht : t ∈ Icc 0 T) : Integrable (b t) μ :=
    (hs.sub hT).mono' (hm t ht) (hb t ht)
  refine ⟨hx.start,hx.stop,?_,?_,?_,?_,?_⟩
  · intro t ht
    have he : ∀ᶠ r in 𝓝[Icc 0 T] t, r ∈ Icc 0 T := self_mem_nhdsWithin
    exact tendsto_integral_filter_of_dominated_convergence (b s - b T)
      (he.mono hm) (he.mono hb) (hs.sub hT) (h.mono fun _ hy => hy.cont t ht)
  · have he : b 0 =ᵐ[μ] fun _ => 0 := h.mono fun _ hy => hy.zero
    exact (integral_congr_ae he).trans (integral_zero X ℝ)
  · intro r hr t ht hrt
    have ha : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hx.stop.le
    exact strict_integral hμ (hi _ (ha hr)) (hi _ (ha ht))
      (h.mono fun _ hy => hy.rise hr ht hrt)
  · intro r hr t ht hrt
    have ha : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hx.start.le
    exact strict_integral hμ (hi _ (ha ht)) (hi _ (ha hr))
      (h.mono fun _ hy => hy.fall hr ht hrt)
  · have hn := strict_integral hμ hT (integrable_zero X ℝ μ)
      (h.mono fun _ hy => hy.last)
    simpa using hn

def field (T g : ℝ) (v e q : X → ℝ → ℝ) (t : ℝ) (x : X) :=
  bias T g (v x) (e x) (q x) t

def total (μ : Measure X) (T g : ℝ) (v e q : X → ℝ → ℝ) (t : ℝ) :=
  ∫ x, field T g v e q t x ∂μ

variable {v d e q : X → ℝ → ℝ}

theorem continuum_profile (hμ : μ ≠ 0)
    (h : ∀ᵐ x ∂μ, Cycle s T g (v x) (d x) (e x) (q x))
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (field T g v e q t) μ)
    (hs : Integrable (field T g v e q s) μ) (hT : Integrable (field T g v e q T) μ) :
    Profile s T (total μ T g v e q) :=
  integrated_profile hμ (field T g v e q) (h.mono fun _ hx => bias_profile hx) hm hs hT

theorem continuum_reversal (hμ : μ ≠ 0)
    (h : ∀ᵐ x ∂μ, Cycle s T g (v x) (d x) (e x) (q x))
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (field T g v e q t) μ)
    (hs : Integrable (field T g v e q s) μ) (hT : Integrable (field T g v e q T) μ) :
    (∃! r : ℝ, r ∈ Ioc 0 T ∧ total μ T g v e q r = 0) ∧
    (∃ r ∈ Ioo s T, total μ T g v e q r = 0 ∧
      (∀ t ∈ Ioo 0 r, 0 < total μ T g v e q t) ∧
      (∀ t ∈ Ioc r T, total μ T g v e q t < 0)) := by
  have hp := continuum_profile hμ h hm hs hT
  exact ⟨profile_unique hp, profile_reversal hp⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.strict_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.integrated_profile
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.continuum_profile
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.continuum_reversal
