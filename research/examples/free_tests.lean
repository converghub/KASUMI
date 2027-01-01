import EvolveSolid
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Time variation of spatial probes integrated against a fixed reference
measure. The compact set contains almost every label. There are no shape
conditions on its boundary or absolute continuity requirements on the measure. -/

noncomputable section
namespace Kasumi.FreeBoundary
open Coupled MeasureTheory Set Filter

variable {μ : Measure Vec} [IsFiniteMeasure μ] {K : Set Vec}

theorem on_compact_integrable (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    {f : Vec → ℝ} (hf : Continuous f) : Integrable f μ := by
  have h : IntegrableOn f K μ := hf.continuousOn.integrableOn_compact hk
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at h

/-- A jointly continuous rate has a single integrable bound on a
compact time neighbourhood and the full set of reference labels. -/
theorem compact_rate (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K) (t : ℝ)
    {F D : ℝ → Vec → ℝ}
    (hc : ∀ s, Continuous (F s)) (hD : Continuous (fun p : ℝ × Vec => D p.1 p.2))
    (hd : ∀ x s, HasDerivAt (fun y => F y x) (D s x) s) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, D t x ∂μ) t := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall t 1).prod hk).exists_bound_of_continuousOn
    hD.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := t) (ε := 1) one_pos
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    (on_compact_integrable hk hs (hc t))
    (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ (integrable_const M) (Eventually.of_forall fun x s _ => hd x s)).2
  exact hs.mono fun x hx s h => hM (s,x) ⟨Metric.ball_subset_closedBall h,hx⟩

theorem scale_rate (x : Vec) (c s : ℝ) :
    HasDerivAt (fun y : ℝ => (1+c*y) • x) (c • x) s := by
  simpa using (((hasDerivAt_id' s).const_mul c).const_add 1).smul_const x

/-- The weight is fixed in the reference configuration, so continuity
of the weight suffices. -/
theorem weighted_rate (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K) (c t : ℝ)
    {f : Vec → ℝ} (hf : ContDiff ℝ 1 f) (w : Vec → ℝ) (hw : Continuous w) :
    HasDerivAt (fun s : ℝ => ∫ x, w x * f ((1+c*s) • x) ∂μ)
      (∫ x, w x * fderiv ℝ f ((1+c*t) • x) (c • x) ∂μ) t := by
  let D (s : ℝ) (x : Vec) := w x * fderiv ℝ f ((1+c*s) • x) (c • x)
  have hmap : Continuous (fun p : ℝ × Vec => (1+c*p.1) • p.2) :=
    (continuous_const.add (continuous_const.mul continuous_fst)).smul continuous_snd
  have hD : Continuous (fun p : ℝ × Vec => D p.1 p.2) :=
    (hw.comp continuous_snd).mul (((hf.continuous_fderiv le_rfl).comp hmap).clm_apply
      (continuous_snd.const_smul c))
  have hc (s : ℝ) : Continuous (fun x : Vec => w x * f ((1+c*s) • x)) :=
    hw.mul (hf.continuous.comp (continuous_id.const_smul _))
  refine compact_rate hk hs t (F := fun s x => w x * f ((1+c*s) • x))
    (D := D) hc hD ?_
  exact fun x s =>
    ((hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (scale_rate x c s)).const_mul (w x)

theorem test_rate (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K) (c t : ℝ)
    {f : Vec → ℝ} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s : ℝ => ∫ x, f ((1+c*s) • x) ∂μ)
      (∫ x, fderiv ℝ f ((1+c*t) • x) (c • x) ∂μ) t := by
  simpa only [one_mul] using weighted_rate hk hs c t hf (fun _ => 1) continuous_const

/-- A spatial vector probe paired with the reference velocity. -/
theorem vector_rate (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K) (c t : ℝ)
    {f : Vec → Vec} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s : ℝ => ∫ x, ∑ i, (c • x) i * f ((1+c*s) • x) i ∂μ)
      (∫ x, ∑ i, (c • x) i * (fderiv ℝ f ((1+c*t) • x) (c • x)) i ∂μ) t := by
  let D (s : ℝ) (x : Vec) :=
    ∑ i, (c • x) i * (fderiv ℝ f ((1+c*s) • x) (c • x)) i
  have hmap : Continuous (fun p : ℝ × Vec => (1+c*p.1) • p.2) :=
    (continuous_const.add (continuous_const.mul continuous_fst)).smul continuous_snd
  have hv : Continuous (fun x : Vec => c • x) := continuous_id.const_smul c
  have hd := ((hf.continuous_fderiv le_rfl).comp hmap).clm_apply
    (continuous_snd.const_smul c)
  refine compact_rate hk hs t
    (F := fun s x => ∑ i, (c • x) i * f ((1+c*s) • x) i) (D := D) ?_ ?_ ?_
  · intro s
    refine continuous_finset_sum _ fun i _ => ?_
    exact ((continuous_apply i).comp hv).mul
      ((continuous_apply i).comp (hf.continuous.comp (continuous_id.const_smul _)))
  · exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp (hv.comp continuous_snd)).mul ((continuous_apply i).comp hd)
  · intro x s
    have h := (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (scale_rate x c s)
    exact HasDerivAt.sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.mp h i).const_mul ((c • x) i)

end Kasumi.FreeBoundary
end

#print axioms Kasumi.FreeBoundary.on_compact_integrable
#print axioms Kasumi.FreeBoundary.compact_rate
#print axioms Kasumi.FreeBoundary.scale_rate
#print axioms Kasumi.FreeBoundary.weighted_rate
#print axioms Kasumi.FreeBoundary.test_rate
#print axioms Kasumi.FreeBoundary.vector_rate
