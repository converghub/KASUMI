import ImpactTracerWeak

/-! A family of smooth tests in one label determines the positive
and negative marginals of a signed density. This yields transport
for discontinuous labels as well as smooth ones. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled MeasureTheory Filter Topology

def tracerCut (a : ℝ) (n : ℕ) (y : ℝ) :=
  (1 + (n : ℝ) * Entropy.ramp (y-a))⁻¹

theorem tracer_denom (a : ℝ) (n : ℕ) (y : ℝ) :
    1 ≤ 1 + (n : ℝ) * Entropy.ramp (y-a) :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))

theorem tracer_cut_smooth (a : ℝ) (n : ℕ) : ContDiff ℝ 1 (tracerCut a n) :=
  (contDiff_const.add (contDiff_const.mul (Entropy.ramp_smooth.comp
    (contDiff_id.sub contDiff_const)))).inv fun y => (zero_lt_one.trans_le (tracer_denom a n y)).ne'

theorem tracer_cut_bound (a : ℝ) (n : ℕ) (y : ℝ) : ‖tracerCut a n y‖ ≤ 1 := by
  have hp := zero_lt_one.trans_le (tracer_denom a n y)
  rw [tracerCut,Real.norm_of_nonneg (inv_pos.mpr hp).le,←one_div]
  exact (div_le_one hp).mpr (tracer_denom a n y)

theorem tracer_cut_limit (a y : ℝ) :
    Tendsto (fun n => tracerCut a n y) atTop (𝓝 (if y ≤ a then (1:ℝ) else 0)) := by
  by_cases h : y ≤ a
  · simp only [if_pos h,tracerCut,Entropy.ramp,max_eq_left (sub_nonpos.mpr h)]
    simp
  rw [if_neg h]
  have hr := (Entropy.ramp_pos (y-a)).mpr (sub_pos.mpr (not_le.mp h))
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop 1 (Tendsto.atTop_mul_const hr tendsto_natCast_atTop_atTop))

variable {μ : Measure X} {F : Scalar} {y : Scalar}

theorem tracer_cut_integral (hy : Measurable y) (hf : Integrable F μ)
    (ht : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∫ z, f (y z) * F z ∂μ) = 0) (a : ℝ) :
    (∫ z in y ⁻¹' Set.Iic a, F z ∂μ) = 0 := by
  let H := fun (n : ℕ) (z : X) => tracerCut a n (y z) * F z
  have hm (n : ℕ) : AEStronglyMeasurable (H n) μ :=
    (((tracer_cut_smooth a n).continuous.measurable.comp hy).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ z ∂μ, ‖H n z‖ ≤ ‖F z‖ := by
    filter_upwards with z
    rw [show H n z = _ from rfl,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (tracer_cut_bound _ _ _)
  have hl : ∀ᵐ z ∂μ, Tendsto (fun n => H n z) atTop
      (𝓝 ((y ⁻¹' Set.Iic a).indicator F z)) := by
    filter_upwards with z
    simpa only [Set.indicator,Set.mem_preimage,Set.mem_Iic,ite_mul,one_mul,zero_mul]
      using (tracer_cut_limit a (y z)).mul_const (F z)
  have hs := tendsto_integral_of_dominated_convergence _ hm hf.norm hb hl
  rw [integral_indicator (hy measurableSet_Iic)] at hs
  have he (n : ℕ) : (∫ z, H n z ∂μ) = 0 := ht _ (tracer_cut_smooth a n)
  simp only [he] at hs
  exact tendsto_nhds_unique hs tendsto_const_nhds

def labelMeasure (μ : Measure X) (y F : Scalar) :=
  (μ.withDensity (fun z => ENNReal.ofReal (F z))).map y

theorem label_marginals (hy : Measurable y) (hf : Integrable F μ)
    (ht : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∫ z, f (y z) * F z ∂μ) = 0) :
    labelMeasure μ y (fun z => max (F z) 0) = labelMeasure μ y (fun z => max (-F z) 0) := by
  have hp (ν : Measure X) : ∀ᵐ z ∂ν, 0 ≤ max (F z) 0 := ae_of_all ν fun _ => le_max_right _ _
  have hn (ν : Measure X) : ∀ᵐ z ∂ν, 0 ≤ max (-F z) 0 := ae_of_all ν fun _ => le_max_right _ _
  haveI : IsFiniteMeasure (μ.withDensity (fun z => ENNReal.ofReal (max (F z) 0))) :=
    isFiniteMeasure_withDensity
      ((lintegral_ofReal_ne_top_iff_integrable hf.pos_part.aestronglyMeasurable (hp μ)).mpr
        hf.pos_part)
  unfold labelMeasure
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply hy measurableSet_Iic,Measure.map_apply hy measurableSet_Iic,
    withDensity_apply _ (hy measurableSet_Iic),withDensity_apply _ (hy measurableSet_Iic),
    ←ofReal_integral_eq_lintegral_ofReal hf.pos_part.integrableOn (hp _),
    ←ofReal_integral_eq_lintegral_ofReal hf.neg_part.integrableOn (hn _)]
  apply congrArg ENNReal.ofReal
  apply sub_eq_zero.mp
  rw [←integral_sub hf.pos_part.integrableOn hf.neg_part.integrableOn]
  simp only [max_zero_sub_max_neg_zero_eq_self]
  exact tracer_cut_integral hy hf ht a

theorem label_pushforward (hy : Measurable y) (hf : Integrable F μ) (hn : ∀ z, 0 ≤ F z)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ t, g t ∂labelMeasure μ y F) = ∫ z, g (y z) * F z ∂μ := by
  rw [labelMeasure,integral_map hy.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae <| ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hn z),smul_eq_mul,mul_comm]

theorem measurable_reweight (hy : Measurable y) (hf : Integrable F μ)
    (ht : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∫ z, f (y z) * F z ∂μ) = 0)
    {g : ℝ → ℝ} (hg : Measurable g) (hi : Integrable (fun z => g (y z) * F z) μ) :
    (∫ z, g (y z) * F z ∂μ) = 0 := by
  have h (f : Scalar) (hs : Integrable f μ) (hb : ∀ z, ‖f z‖ ≤ ‖F z‖) :
      Integrable (fun z => g (y z) * f z) μ := by
    refine hi.mono (((hg.comp hy).aestronglyMeasurable).mul hs.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)
  have hp := h _ hf.pos_part (by
    intro z
    rcases le_total 0 (F z) with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h,norm_zero]
    exact norm_nonneg _)
  have hn := h _ hf.neg_part (by
    intro z
    rcases le_total 0 (-F z) with h|h
    · rw [max_eq_left h,norm_neg]
    rw [max_eq_right h,norm_zero]
    exact norm_nonneg _)
  have e := congrArg (fun ν : Measure ℝ => ∫ t, g t ∂ν) (label_marginals hy hf ht)
  dsimp only at e
  rw [label_pushforward hy hf.pos_part (fun _ => le_max_right _ _) hg,
    label_pushforward hy hf.neg_part (fun _ => le_max_right _ _) hg] at e
  have q := sub_eq_zero.mpr e
  rw [←integral_sub hp hn] at q
  simpa only [←mul_sub,max_zero_sub_max_neg_zero_eq_self] using q

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.tracer_denom
#print axioms Kasumi.Impact.Solution.tracer_cut_smooth
#print axioms Kasumi.Impact.Solution.tracer_cut_bound
#print axioms Kasumi.Impact.Solution.tracer_cut_limit
#print axioms Kasumi.Impact.Solution.tracer_cut_integral
#print axioms Kasumi.Impact.Solution.label_marginals
#print axioms Kasumi.Impact.Solution.label_pushforward
#print axioms Kasumi.Impact.Solution.measurable_reweight
