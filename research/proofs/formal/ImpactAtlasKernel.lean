import ImpactAtlasRamp
import ImpactAtlasLocal
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Straighten one fibre at a time. Dominating on the rescaled product avoids
assuming uniform convergence of the trace, even at arbitrarily close sheets. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

def Sign (s : ℝ) := s = 1 ∨ s = -1

def Trace (g : Graph) (s : ℝ) (f : Scalar) (T : Vec → ℝ) :=
  ∀ᵐ y ∂volume, Tendsto (fun t => f (offset g y (s*t))) (𝓝[>] 0) (𝓝 (T y))

abbrev Pair := ℝ × Vec
abbrev prodVol := (volume : Measure ℝ).prod (volume : Measure Vec)

variable (g : Graph) (s : ℝ) (f : Scalar)

def rescaled (n : ℕ) (a : Pair) :=
  weight a.1 * f (offset g a.2 (s*(a.1/scale n)))

theorem rescaled_meas (n : ℕ) (hf : Measurable f) :
    Measurable (rescaled g s f n) := by
  have h : Continuous (fun a : Pair => offset g a.2 (s * (a.1 / scale n))) :=
    Continuous.finInsertNth (π := fun _ => ℝ) g.n
      ((g.smooth.continuous.comp continuous_snd).add
        (continuous_const.mul (continuous_fst.div_const _))) continuous_snd
  exact (weight_cont.measurable.comp measurable_fst).mul (hf.comp h.measurable)

theorem rescaled_bound (n : ℕ) (a : Pair) {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) :
    ‖rescaled g s f n a‖ ≤ ‖weight a.1‖ *
      (project g.n '' tsupport f).indicator (fun _ => M) a.2 := by
  rw [rescaled,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases ha : a.2 ∈ project g.n '' tsupport f
  · rw [indicator_of_mem ha]
    exact h _
  rw [indicator_of_not_mem ha,norm_le_zero_iff]
  by_contra h'
  exact ha ⟨_,subset_tsupport f h',project_ins _ _ _⟩

theorem fibre_rescale (hs : Sign s) (n : ℕ) (y : Vec) :
    (∫ t, kernel g s n (ins g.n t y) * f (ins g.n t y)) =
      ∫ t, rescaled g s f n (t,y) := by
  rw [←integral_add_left_eq_self (fun t => kernel g s n (ins g.n t y) * f (ins g.n t y))
    (g.height y)]
  simp only [kernel,level_ins,add_sub_cancel_left,mul_assoc,integral_const_mul]
  let F := fun t => weight (scale n * (s*t)) * f (offset g y t)
  have he : |scale n * s| = scale n := by
    rw [abs_mul,abs_of_pos (scale_pos n)]
    rcases hs with rfl|rfl <;> simp
  have hq : (∫ t, F (t/(scale n*s))) = scale n * ∫ t, F t := by
    rw [Measure.integral_comp_div,he,smul_eq_mul]
  change scale n * (∫ t, F t) = _
  rw [←hq]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have e : t/(scale n*s) = s*(t/scale n) := by
    rcases hs with rfl|rfl <;> simp [div_neg_eq_neg_div]
  have h : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  change weight (scale n * (s*(t/(scale n*s)))) * f (offset g y (t/(scale n*s))) = _
  rw [←mul_assoc,mul_div_cancel₀ _ (mul_ne_zero (scale_pos n).ne' h),e]
  rfl

theorem concentration (hs : Sign s) (hf : Nice f) (hc : HasCompactSupport f)
    {T : Vec → ℝ} (ht : Trace g s f T) :
    Tendsto (fun n => ∫ x, kernel g s n x * f x) atTop (𝓝 (∫ y, T y)) := by
  obtain ⟨M,hm⟩ := hf.bound_all hc
  let u := (project g.n '' tsupport f).indicator (fun _ => M)
  have hk := IsCompact.image (s := tsupport f) hc (project_smooth g.n).continuous
  have hu : Integrable u volume := (integrable_indicator_iff hk.measurableSet).mpr
    (integrableOn_const.mpr (.inr hk.measure_lt_top))
  have hd := weight_integrable.norm.mul_prod hu
  have hb (n : ℕ) : ∀ᵐ a ∂prodVol, ‖rescaled g s f n a‖ ≤ ‖weight a.1‖ * u a.2 :=
    Eventually.of_forall fun a => rescaled_bound g s f n a hm
  have ha (n : ℕ) : Integrable (rescaled g s f n) prodVol :=
    hd.mono' (rescaled_meas g s f n hf.meas).aestronglyMeasurable (hb n)
  have he (n : ℕ) : (∫ x, kernel g s n x * f x) = ∫ a, rescaled g s f n a ∂prodVol := by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Slot => ℝ) g.n).symm
    have ep : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Slot => ℝ) g.n).symm _
    let F := fun x => kernel g s n x * f x
    have hF : Integrable F volume :=
      ((nice (kernel_cont g s n)).mul hf).integrable hc.mul_left
    have hi : Integrable (F ∘ e) prodVol := (ep.integrable_comp_emb e.measurableEmbedding).mpr hF
    rw [←ep.integral_comp e.measurableEmbedding]
    change (∫ a, (F ∘ e) a ∂prodVol) = _
    rw [integral_prod_symm _ hi,integral_prod_symm _ (ha n)]
    exact integral_congr_ae (Eventually.of_forall (fibre_rescale g s f hs n))
  have hl : ∀ᵐ a ∂prodVol, Tendsto (fun n => rescaled g s f n a) atTop
      (𝓝 (weight a.1 * T a.2)) := by
    apply (Measure.quasiMeasurePreserving_snd.ae ht).mono
    intro a h
    by_cases ha : a.1 ∈ Icc (1:ℝ) 2
    · have l : Tendsto (fun n => a.1 / scale n) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨scale_lim.const_div_atTop _,
          Eventually.of_forall fun n => div_pos (zero_lt_one.trans_le ha.1) (scale_pos n)⟩
      exact (h.comp l).const_mul _
    simp only [rescaled,weight_zero _ ha,zero_mul]
    exact tendsto_const_nhds
  have H := tendsto_integral_of_dominated_convergence (μ := prodVol)
    (fun a => ‖weight a.1‖ * u a.2)
    (fun n => (ha n).aestronglyMeasurable) hd hb hl
  simp only [he]
  simpa only [prodVol,integral_prod_mul,weight_unit,one_mul] using H

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.rescaled_meas
#print axioms Kasumi.Impact.Atlas.rescaled_bound
#print axioms Kasumi.Impact.Atlas.fibre_rescale
#print axioms Kasumi.Impact.Atlas.concentration
