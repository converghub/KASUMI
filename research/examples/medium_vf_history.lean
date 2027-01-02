import medium_fb_system

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath
open Set Filter
open scoped Topology NNReal


/-! A material first law on any time interval. No prescribed geometry,
density monotonicity, Mach number or steady-profile assumption. -/

variable {a b g : ℝ} {v d e q : ℝ → ℝ}

/-- For a calorically perfect gas g is the ratio of specific heats minus one.
The source q is specific power and can include exchange of either sign. -/
structure FirstLaw (a b g : ℝ) (v d e q : ℝ → ℝ) : Prop where
  order : a ≤ b
  pos : ∀ t ∈ Icc a b, 0 < v t
  volume : ∀ t ∈ Icc a b, HasDerivAt v (d t) t
  energy : ∀ t ∈ Icc a b, HasDerivAt e (q t - g * e t * d t / v t) t
  source : ContinuousOn q (Icc a b)

def excess (a b g : ℝ) (v e : ℝ → ℝ) := e b - (v a / v b)^g * e a
def factor (b g : ℝ) (v : ℝ → ℝ) (t : ℝ) := (v t / v b)^g

theorem weighted_rate (h : FirstLaw a b g v d e q) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun r => factor b g v r * e r) (factor b g v t * q t) t := by
  have hv := h.pos t ht
  have hb := h.pos b (right_mem_Icc.mpr h.order)
  have hn : v t / v b ≠ 0 := by positivity
  refine ((((h.volume t ht).div_const (v b)).rpow_const
    (p := g) (.inl hn)).mul (h.energy t ht)).congr_deriv ?_
  unfold factor
  rw [Real.rpow_sub_one hn]
  field_simp
  ring

theorem weighted_integrable (h : FirstLaw a b g v d e q) :
    IntervalIntegrable (fun t => factor b g v t * q t) MeasureTheory.volume a b := by
  have hv : ContinuousOn v (Icc a b) := fun t ht =>
    (h.volume t ht).continuousAt.continuousWithinAt
  have hb := h.pos b (right_mem_Icc.mpr h.order)
  have hf : ContinuousOn (factor b g v) (Icc a b) :=
    (hv.div_const (v b)).rpow_const (fun t ht =>
      .inl (div_pos (h.pos t ht) hb).ne')
  exact (hf.mul h.source).intervalIntegrable_of_Icc h.order

theorem history_identity (h : FirstLaw a b g v d e q) :
    excess a b g v e = ∫ t in a..b, factor b g v t * q t := by
  have hb := h.pos b (right_mem_Icc.mpr h.order)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => weighted_rate h (show t ∈ Icc a b by simpa [uIcc_of_le h.order] using ht))
    (weighted_integrable h)
  simpa [excess,factor,div_self hb.ne'] using ht.symm

theorem history_gap (h : FirstLaw a b g v d e q) :
    excess a b g v e - (∫ t in a..b, q t) =
      ∫ t in a..b, (factor b g v t - 1) * q t := by
  simp_rw [sub_mul,one_mul]
  rw [history_identity h,intervalIntegral.integral_sub (weighted_integrable h)
    (h.source.intervalIntegrable_of_Icc h.order)]

theorem history_bounds (h : FirstLaw a b g v d e q)
    (hq : ∀ t ∈ Icc a b, 0 ≤ q t) {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hw : ∀ t ∈ Icc a b, factor b g v t ∈ Icc l u) :
    (∫ t in a..b, q t) ∈ Icc (excess a b g v e / u) (excess a b g v e / l) := by
  have hi := h.source.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h.order
  rw [history_identity h]
  constructor
  · rw [div_le_iff₀ hu,mul_comm,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h.order (weighted_integrable h)
      (hi.const_mul u) fun t ht => mul_le_mul_of_nonneg_right (hw t ht).2 (hq t ht)
  · rw [le_div_iff₀ hl,mul_comm,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h.order (hi.const_mul l)
      (weighted_integrable h) fun t ht => mul_le_mul_of_nonneg_right (hw t ht).1 (hq t ht)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.weighted_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.weighted_integrable
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.history_identity
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.history_gap
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.history_bounds
