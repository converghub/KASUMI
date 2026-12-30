import ImpactApex

/-! Change of variables for physical integrands which may be singular at
the initial time. The zero-width fibres carry no weighted measure. We can
therefore replace the chart on just those fibres by an invertible affine
map, and transport integrability in both directions. -/

noncomputable section
namespace Kasumi.Impact.Apex
open Coupled Wedge MeasureTheory Filter Topology

variable {a b : ℝ} {l r : Line} {C F : Current} {φ : Scalar}

/-- On a collapsed fibre the scaling of the auxiliary bijection is arbitrary. -/
def fibreScale (l r : Line) (t : ℝ) := if width l r t = 0 then 1 else width l r t

theorem fibreScale_ne (l r : Line) (t : ℝ) : fibreScale l r t ≠ 0 := by
  unfold fibreScale
  split <;> simp_all

theorem width_cont (l r : Line) : Continuous (fun z : X => width l r (z 0)) := by
  unfold width pos
  fun_prop

theorem fibreScale_measurable (l r : Line) : Measurable (fun z : X => fibreScale l r (z 0)) := by
  have h := (width_cont l r).measurable
  exact Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const h

def coords (l r : Line) : X ≃ᵐ X where
  toFun z := ![z 0, pos l (z 0) + fibreScale l r (z 0) * z 1, z 2, z 3]
  invFun z := ![z 0, (z 1 - pos l (z 0)) / fibreScale l r (z 0), z 2, z 3]
  left_inv z := by
    funext i
    fin_cases i
    · rfl
    · change (pos l (z 0) + fibreScale l r (z 0) * z 1 - pos l (z 0)) / fibreScale l r (z 0) = z 1
      rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (fibreScale_ne _ _ _)]
    · rfl
    · rfl
  right_inv z := by
    funext i
    fin_cases i
    · rfl
    · change pos l (z 0) + fibreScale l r (z 0) * ((z 1 - pos l (z 0)) / fibreScale l r (z 0)) = z 1
      rw [mul_div_cancel₀ _ (fibreScale_ne _ _ _),add_sub_cancel]
    · rfl
    · rfl
  measurable_toFun := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact (continuous_apply 0).measurable
    · exact (measurable_const.add (measurable_const.mul (continuous_apply 0).measurable)).add
        ((fibreScale_measurable l r).mul (continuous_apply 1).measurable)
    · exact (continuous_apply 2).measurable
    · exact (continuous_apply 3).measurable
  measurable_invFun := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact (continuous_apply 0).measurable
    · exact ((continuous_apply 1).measurable.sub
        (measurable_const.add (measurable_const.mul (continuous_apply 0).measurable))).div
          (fibreScale_measurable l r)
    · exact (continuous_apply 2).measurable
    · exact (continuous_apply 3).measurable

def weightedVolume (a b : ℝ) (l r : Line) : Measure X :=
  (volume.restrict (reference a b)).withDensity (fun z => ENNReal.ofReal (width l r (z 0)))

theorem coords_ae (ho : Ordered a b l r) (f : Scalar) :
    (fun z => (ENNReal.ofReal (width l r (z 0))).toReal • f (coords l r z))
      =ᵐ[volume.restrict (reference a b)] fun z => width l r (z 0) * f (chart l r z) := by
  filter_upwards [ae_reference a b] with z hz
  have hw : 0 ≤ width l r (z 0) := sub_nonneg.mpr (ho _ ((reference_iff z).mp hz.1).1)
  rw [ENNReal.toReal_ofReal hw,smul_eq_mul]
  by_cases he : width l r (z 0) = 0
  · rw [he,zero_mul,zero_mul]
  have eq : coords l r z = chart l r z := by
    change ![z 0, pos l (z 0) + fibreScale l r (z 0) * z 1, z 2, z 3] = _
    rw [fibreScale,if_neg he]
    rfl
  rw [eq]

theorem coords_integral (ho : Ordered a b l r) (f : Scalar) :
    (∫ z, f (coords l r z) ∂weightedVolume a b l r) = weighted a b l r f := by
  rw [weightedVolume,integral_withDensity_eq_integral_toReal_smul
    (width_cont l r).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (coords_ae ho f)

theorem coords_integrable (ho : Ordered a b l r) (f : Scalar) :
    Integrable (f ∘ coords l r) (weightedVolume a b l r) ↔
    IntegrableOn (fun z => width l r (z 0) * f (chart l r z)) (reference a b) volume := by
  rw [weightedVolume,integrable_withDensity_iff_integrable_smul'
    (width_cont l r).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integrable_congr (coords_ae ho f)

/-- Continuous probes determine finite measures on the space-time chart. -/
theorem measure_ext {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : Scalar, Continuous g → (∫ z, g z ∂μ) = ∫ z, g z ∂ν) : μ = ν := by
  have hc (s : Set X) (hs : IsClosed s) : μ s = ν s := by
    obtain ⟨δ, -, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    let g : ℕ → Scalar := fun n z => thickenedIndicator (hp n) s z
    have cont (n : ℕ) : Continuous (g n) :=
      NNReal.continuous_coe.comp (thickenedIndicator (hp n) s).continuous
    have t (ρ : Measure X) [IsFiniteMeasure ρ] :
        Tendsto (fun n => ∫ z, g n z ∂ρ) atTop (𝓝 (ρ.real s)) := by
      rw [←integral_indicator_one hs.measurableSet]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (cont n).aestronglyMeasurable) (integrable_const _) ?_ ?_
      · intro n
        apply Eventually.of_forall
        intro z
        rw [Real.norm_eq_abs,NNReal.abs_eq]
        exact NNReal.coe_le_coe.mpr (thickenedIndicator_le_one _ _ _)
      · apply Eventually.of_forall
        intro z
        have e := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hp ht s) z
        rw [hs.closure_eq] at e
        by_cases hz : z ∈ s <;> simpa [g,hz] using NNReal.tendsto_coe.mpr e
    have tm := t μ
    simp_rw [fun n => h (g n) (cont n)] at tm
    exact (measureReal_eq_measureReal_iff (measure_ne_top μ s) (measure_ne_top ν s)).mp
      (tendsto_nhds_unique tm (t ν))
  exact ext_of_generate_finite _ (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed hc (hc _ isClosed_univ)

theorem coords_preserving (ho : Ordered a b l r) :
    MeasurePreserving (coords l r) (weightedVolume a b l r)
      (volume.restrict (region a b l r)) := by
  haveI : IsFiniteMeasure (weightedVolume a b l r) := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    apply (coords_integrable ho (fun _ => 1)).mpr
    exact ((width_cont l r).mul continuous_const).integrableOn_Icc
  haveI : IsFiniteMeasure (volume.restrict (region a b l r)) :=
    isFiniteMeasure_restrict.mpr (region_compact ho).measure_lt_top.ne
  refine ⟨(coords l r).measurable,measure_ext ?_⟩
  intro g hg
  rw [(coords l r).measurableEmbedding.integral_map,coords_integral ho]
  exact (bulk_change ho hg).symm

theorem weighted_eq_bulk (ho : Ordered a b l r) (f : Scalar) :
    weighted a b l r f = bulk a b l r f := by
  rw [←coords_integral ho]
  exact (coords_preserving ho).integral_comp' f

theorem integrable_iff (ho : Ordered a b l r) (f : Scalar) :
    IntegrableOn (fun z => width l r (z 0) * f (chart l r z)) (reference a b) volume ↔
    IntegrableOn f (region a b l r) volume := by
  rw [←coords_integrable ho]
  exact (coords_preserving ho).integrable_comp_emb (coords l r).measurableEmbedding

namespace Regular

theorem bulk_integrable (h : Regular a b l r C F) (ho : Ordered a b l r) :
    IntegrableOn (divergence C) (region a b l r) volume :=
  (integrable_iff ho _).mp h.integrable

end Regular

theorem bulk_gauss (hab : a < b) (ho : Ordered a b l r) (h : Regular a b l r C F) :
    bulk a b l r (divergence C) =
    slice b (pos l b) (pos r b) C - slice a (pos l a) (pos r a) C +
      (face a b r C - face a b l C) + walls a b l r C := by
  rw [←weighted_eq_bulk ho]
  exact gauss hab ho h

theorem ae_region (ho : Ordered a b l r) :
    ∀ᵐ z ∂volume.restrict (region a b l r), z ∈ region a b l r ∧ a < z 0 := by
  have hn : ∀ᵐ z : X ∂volume, z 0 ≠ a :=
    Measure.ae_eval_ne (fun _ : Slot => (volume : Measure ℝ)) 0 a
  filter_upwards [ae_restrict_mem (region_compact ho).measurableSet,
    ae_restrict_of_ae hn] with z hz he
  exact ⟨hz,lt_of_le_of_ne hz.1.1 he.symm⟩

namespace Regular

theorem test_rate_ae (h : Regular a b l r C F) (ho : Ordered a b l r)
    (hp : ContDiff ℝ 1 φ) :
    divergence (Wedge.test φ C) =ᵐ[volume.restrict (region a b l r)]
      fun z => work φ C z + φ z * divergence C z := by
  filter_upwards [ae_region ho] with z hz
  obtain ⟨hz,ht⟩ := hz
  rw [←chart_image ho] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  have e (i : Slot) : dx i (Wedge.test φ C i) (chart l r y) =
      φ (chart l r y) * dx i (C i) (chart l r y) + C i (chart l r y) * dx i φ (chart l r y) :=
    Chart.product (hp.differentiable le_rfl _) (h.physical i y hy ht) i
  simp only [divergence,work,e,Finset.sum_add_distrib,Finset.mul_sum,add_comm]

theorem source_integrable (h : Regular a b l r C F) (ho : Ordered a b l r)
    (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (fun z => φ z * divergence C z) (region a b l r) volume :=
  IntegrableOn.continuousOn_mul hp.continuous.continuousOn (h.bulk_integrable ho)
    (region_compact ho)

theorem work_integrable (h : Regular a b l r C F) (ho : Ordered a b l r)
    (hp : ContDiff ℝ 1 φ) : IntegrableOn (work φ C) (region a b l r) volume := by
  refine Integrable.congr (Integrable.sub ((h.test hp).bulk_integrable ho)
    (h.source_integrable ho hp)) ?_
  filter_upwards [h.test_rate_ae ho hp] with z hz
  rw [Pi.sub_apply,hz,add_sub_cancel_right]

end Regular

/-- Physical test identity, including integrable sources unbounded at the apex. -/
theorem weak_source (hab : a < b) (ho : Ordered a b l r) (h : Regular a b l r C F)
    {f : Scalar} (hd : ∀ z ∈ region a b l r, a < z 0 → divergence C z = f z)
    (hp : ContDiff ℝ 1 φ) :
    bulk a b l r (work φ C) + bulk a b l r (fun z => φ z * f z) =
    slice b (pos l b) (pos r b) (test φ C) - slice a (pos l a) (pos r a) (test φ C) +
      (face a b r (test φ C) - face a b l (test φ C)) + walls a b l r (test φ C) := by
  have he : (fun z => φ z * divergence C z) =ᵐ[volume.restrict (region a b l r)]
      fun z => φ z * f z :=
    (ae_region ho).mono fun z hz => congrArg (φ z * ·) (hd z hz.1 hz.2)
  rw [←bulk_gauss hab ho (h.test hp)]
  unfold bulk
  rw [←integral_congr_ae he,←integral_add (h.work_integrable ho hp)
    (h.source_integrable ho hp)]
  exact integral_congr_ae (h.test_rate_ae ho hp).symm

theorem weak (hab : a < b) (ho : Ordered a b l r) (h : Regular a b l r C F)
    (hd : ∀ z ∈ region a b l r, a < z 0 → divergence C z = 0) (hp : ContDiff ℝ 1 φ) :
    bulk a b l r (work φ C) =
    slice b (pos l b) (pos r b) (test φ C) - slice a (pos l a) (pos r a) (test φ C) +
      (face a b r (test φ C) - face a b l (test φ C)) + walls a b l r (test φ C) := by
  simpa only [bulk,mul_zero,integral_zero,add_zero] using
    weak_source hab ho h (f := fun _ => 0) hd hp

end Kasumi.Impact.Apex
#print axioms Kasumi.Impact.Apex.fibreScale_ne
#print axioms Kasumi.Impact.Apex.width_cont
#print axioms Kasumi.Impact.Apex.fibreScale_measurable
#print axioms Kasumi.Impact.Apex.coords_ae
#print axioms Kasumi.Impact.Apex.coords_integral
#print axioms Kasumi.Impact.Apex.coords_integrable
#print axioms Kasumi.Impact.Apex.measure_ext
#print axioms Kasumi.Impact.Apex.coords_preserving
#print axioms Kasumi.Impact.Apex.weighted_eq_bulk
#print axioms Kasumi.Impact.Apex.integrable_iff
#print axioms Kasumi.Impact.Apex.Regular.bulk_integrable
#print axioms Kasumi.Impact.Apex.bulk_gauss
#print axioms Kasumi.Impact.Apex.ae_region
#print axioms Kasumi.Impact.Apex.Regular.test_rate_ae
#print axioms Kasumi.Impact.Apex.Regular.source_integrable
#print axioms Kasumi.Impact.Apex.Regular.work_integrable
#print axioms Kasumi.Impact.Apex.weak_source
#print axioms Kasumi.Impact.Apex.weak
