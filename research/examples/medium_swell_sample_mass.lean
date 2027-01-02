import medium_swell_distance
import medium_swell_reduce

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set
open scoped RealInnerProductSpace NNReal

def lakePrism (a b c d : ℝ) :=
  univ.pi (![Icc (-1:ℝ) 1,Icc a b,Icc c d] : Axis → Set ℝ)

theorem prism_slice (f : ℝ → ℝ) {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    (∫ x : Vec in lakePrism a b c d, f (x 0)) =
      (b-a)*(d-c) * ∫ z in (-1:ℝ)..1, f z := by
  let S : Axis → Set ℝ := ![Icc (-1:ℝ) 1,Icc a b,Icc c d]
  let μ : Axis → Measure ℝ := fun i => volume.restrict (S i)
  haveI hi (i : Axis) : IsFiniteMeasure (μ i) := by
    apply isFiniteMeasure_restrict.mpr
    fin_cases i <;> exact isCompact_Icc.measure_ne_top
  let ν := Measure.pi (fun j : Fin 2 => μ ((0 : Axis).succAbove j))
  have hp := measurePreserving_piFinSuccAbove (α:=fun _ : Fin 3 => ℝ) μ 0
  have hv : ν.real univ = (b-a)*(d-c) := by
    rw [measureReal_def,show ν = Measure.pi _ from rfl,Measure.pi_univ,Fin.prod_univ_two,
      ENNReal.toReal_mul]
    change (volume.restrict (Icc a b) univ).toReal * (volume.restrict (Icc c d) univ).toReal = _
    simp [Real.volume_Icc,ENNReal.toReal_ofReal,sub_nonneg.mpr ha,sub_nonneg.mpr hc]
  rw [lakePrism,volume_pi,Measure.restrict_pi_pi]
  calc
    _ = ∫ y : ℝ × (Fin 2 → ℝ), f y.1 ∂(μ 0).prod ν := hp.integral_comp' (fun y => f y.1)
    _ = _ := by
      rw [integral_fun_fst,hv,smul_eq_mul,intervalIntegral.integral_of_le (by norm_num),
        ← integral_Icc_eq_integral_Ioc]
      rfl

theorem lake_mass_cover :
    lake.mass ≤ lake.vol + volume.restrict (lakePrism (-1) 0 (-1) 1) +
      volume.restrict (lakePrism (-3/4) (-1/4) (-1/4) (1/4)) := by
  have hi (p : Vec) (hp : p ∈ lake.region) (i : Axis) : p i ∈ Icc (-1:ℝ) 1 := by
    change p ∈ Metric.closedBall (0 : Vec) 1 at hp
    rw [Metric.mem_closedBall,dist_zero_right] at hp
    exact abs_le.mp ((norm_le_pi_norm p i).trans hp)
  have hu : lake.liquid ∪ lake.solid ⊆ lakePrism (-1) 0 (-1) 1 := by
    intro p hp
    have hh : p ∈ lake.region ∧ p 1 ≤ 0 := by
      rcases hp with h|h
      · exact h.1
      · exact ⟨h.1,(Benchmark.under (x:=p) h.2).2.trans (by norm_num)⟩
    intro i _
    fin_cases i
    · exact hi p hh.1 0
    · exact ⟨(hi p hh.1 1).1,hh.2⟩
    · exact hi p hh.1 2
  have hs : lake.solid ⊆ lakePrism (-3/4) (-1/4) (-1/4) (1/4) := by
    intro p hp i _
    have h : (p 0 + 1/2)^2 + (p 1 + 1/2)^2 + (p 2)^2 ≤ 1/16 := hp.2
    fin_cases i
    · exact hi p hp.1 0
    · change p 1 ∈ Icc (-3/4:ℝ) (-1/4)
      exact ⟨by nlinarith [sq_nonneg (p 0 + 1/2),sq_nonneg (p 1 + 3/4),sq_nonneg (p 2)],
        (Benchmark.under (x:=p) hp.2).2⟩
    · change p 2 ∈ Icc (-1/4:ℝ) (1/4)
      constructor <;> nlinarith [sq_nonneg (p 0 + 1/2),sq_nonneg (p 1 + 1/2),
        sq_nonneg (p 2 + 1/4),sq_nonneg (p 2 - 1/4)]
  rw [Body.mass,show lake.liquidExtra = 1 from rfl,show lake.solidExtra = 2 from rfl,
    one_smul,two_smul,← add_assoc,add_assoc lake.vol,
    ← Measure.restrict_union lake.partition.2.2.2
      (lake.compact.measurableSet.inter lake.hard)]
  have hv : lake.vol ≤ volume := Measure.restrict_le_self
  exact add_le_add (add_le_add le_rfl (Measure.restrict_mono hu hv)) (Measure.restrict_mono hs hv)

theorem prism_moment (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ s, 0 ≤ f s) :
    (∫ x : Vec, f (x 0) ∂lake.mass) ≤ 25/4 * ∫ z in (-1:ℝ)..1, f z := by
  have hc : Continuous (fun x : Vec => f (x 0)) := hf.comp (continuous_apply 0)
  have hi (a b c d : ℝ) :
      Integrable (fun x : Vec => f (x 0)) (volume.restrict (lakePrism a b c d)) := by
    apply hc.continuousOn.integrableOn_compact
    apply isCompact_univ_pi
    intro i
    fin_cases i <;> exact isCompact_Icc
  have hv : Integrable (fun x : Vec => f (x 0)) lake.vol :=
    hc.continuousOn.integrableOn_compact lake.compact
  have hj := hi (-1) 0 (-1) 1
  have hk := hi (-3/4) (-1/4) (-1/4) (1/4)
  have h := integral_mono_measure lake_mass_cover
    (Filter.Eventually.of_forall (fun x => hn (x 0))) ((hv.add_measure hj).add_measure hk)
  rw [integral_add_measure (hv.add_measure hj) hk,integral_add_measure hv hj,lake_slice,
    prism_slice f (show (-1:ℝ) ≤ 0 by norm_num) (by norm_num),
    prism_slice f (by norm_num) (by norm_num)] at h
  refine h.trans_eq ?_
  ring

theorem sample_moments : axialMass ≤ 5/8 ∧ mass2 lake ≤ 70/3 := by
  constructor
  · have hc : Continuous (fun x : ℝ => x^4/4) := by fun_prop
    have h := prism_moment _ hc (fun _ => by positivity)
    have hd (x : ℝ) (_ : x ∈ uIcc (-1:ℝ) 1) :
        HasDerivAt (fun x => x^5/20) (x^4/4) x := by
      exact (((hasDerivAt_id' x).pow 5).div_const 20).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)] at h
    exact h.trans_eq (by norm_num)
  · have hc : Continuous (fun x : ℝ => (profile x)^2) := profile_smooth.continuous.pow 2
    have h := prism_moment _ hc (fun _ => sq_nonneg _)
    have hd (x : ℝ) (_ : x ∈ uIcc (-1:ℝ) 1) :
        HasDerivAt (fun x => x+2*x^3/3+x^5/5) ((profile x)^2) x := by
      have d := hasDerivAt_id' x
      refine ((d.add (((d.pow 3).const_mul 2).div_const 3)).add
        ((d.pow 5).div_const 5)).congr_deriv ?_
      norm_num [profile]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)] at h
    exact h.trans_eq (by norm_num)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.prism_slice
#print axioms Kasumi.FreeBoundary.Medium.lake_mass_cover
#print axioms Kasumi.FreeBoundary.Medium.prism_moment
#print axioms Kasumi.FreeBoundary.Medium.sample_moments
