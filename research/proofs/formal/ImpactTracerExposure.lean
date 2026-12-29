import ImpactTracerDilation

/-! The mass removed from viscous heating is still transported.
At time t the release contributes a density proportional to the age
of the fan. Its time integral recovers the exact exposure deficit. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
variable {f : ℝ → ℝ}

theorem dilating_marginal (h : S.Oriented) (hf : Continuous f) :
    IntegrableOn (fun z => dilatingMass d w b i z * f (z 0)) w.box volume ∧
    (∫ z in w.box, dilatingMass d w b i z * f (z 0)) =
      if S.water.delta S.load < 0
      then Release.uptake S * ∫ t in S.arrive..w.finish, (t-S.arrive)*f t
      else 0 := by
  by_cases hn : S.water.delta S.load < 0
  · rw [if_pos hn]
    have hc : MeasurableSet (Release.fanRegion w) :=
      (region_compact (Release.fan_ordered w hn)).measurableSet
    have he : (fun z => dilatingMass d w b i z * f (z 0)) =ᵐ[volume.restrict w.box]
        (Release.fanRegion w).indicator (fun z => materialMass d w b i .liquid 0 z * f (z 0)) := by
      filter_upwards [dilating_support d w b i hn] with z hz
      rw [hz,Set.indicator_mul_left _ _ (fun z : X => f (z 0))]
    have hi := (mass_marginal d w b i .liquid h hf).1
    refine ⟨(Integrable.indicator hi hc).congr he.symm,?_⟩
    rw [integral_congr_ae he,setIntegral_indicator hc,
      Set.inter_eq_right.mpr (Release.fan_subset d w h hn)]
    have hm := Release.fan_marginal S.water.post S.water.v S.depth S.arrive
      (S.water.range S.load) hn w.late.le f
    rw [←(Release.positions hn).1,←(Release.positions hn).2,bulk] at hm
    refine Eq.trans ?_ hm
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hc,
      ae_restrict_of_ae_restrict_of_subset (Release.fan_subset d w h hn) (fan_membership w)] with z hz hl
    exact congrArg (· * f (z 0))
      (dilating_fan d w b i hn (Release.fan_subset d w h hn hz) (hl.mp hz)).2
  simp [dilating_zero d w b i hn,hn]

theorem shearing_marginal (h : S.Oriented) (hf : Continuous f) :
    IntegrableOn (fun z => shearingMass d w b i z * f (z 0)) w.box volume ∧
    (∫ z in w.box, shearingMass d w b i z * f (z 0)) =
      waterMass S * (∫ t in w.start..w.finish, f t) -
      if S.water.delta S.load < 0
      then Release.uptake S * ∫ t in S.arrive..w.finish, (t-S.arrive)*f t
      else 0 := by
  have hi := (mass_marginal d w b i .liquid h hf).1
  obtain ⟨hj,he⟩ := dilating_marginal d w b i h hf
  simp only [shear_complement,sub_mul (materialMass d w b i .liquid 0 _) _ _]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,fixed_marginal d w b i .liquid h (by decide) hf]
  simp [stock,feed]

theorem tracer_age (a e : ℝ) :
    (∫ t in a..e, (t-a)*1) = (e-a)^2/2 := by
  have hd (t : ℝ) : HasDerivAt (fun x => (x-a)^2/2) ((t-a)*1) t := by
    apply ((((hasDerivAt_id' t).sub_const a).pow 2).div_const 2).congr_deriv
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

theorem dilating_total (h : S.Oriented) :
    IntegrableOn (dilatingMass d w b i) w.box volume ∧
    (∫ z in w.box, dilatingMass d w b i z) = waterMass S * elapsed w - exposure w := by
  have ht := dilating_marginal d w b i h (continuous_const (y := (1:ℝ)))
  rw [tracer_age] at ht
  simp only [mul_one] at ht
  refine ⟨ht.1,?_⟩
  rw [ht.2,exposure,Release.exposure,Release.deficit]
  split <;> ring

theorem shearing_total (h : S.Oriented) :
    IntegrableOn (shearingMass d w b i) w.box volume ∧
    (∫ z in w.box, shearingMass d w b i z) = exposure w := by
  have ht := shearing_marginal d w b i h (continuous_const (y := (1:ℝ)))
  rw [tracer_age,time_integral] at ht
  simp only [mul_one] at ht
  refine ⟨ht.1,?_⟩
  rw [ht.2,exposure,Release.exposure,Release.deficit]
  split <;> ring

theorem dilating_positive (h : S.Oriented) :
    0 < (∫ z in w.box, dilatingMass d w b i z) ↔ S.water.delta S.load < 0 := by
  rw [(dilating_total d w b i h).2,sub_pos]
  exact (exposure_bounds w).2.2

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.dilating_marginal
#print axioms Kasumi.Impact.Solution.shearing_marginal
#print axioms Kasumi.Impact.Solution.tracer_age
#print axioms Kasumi.Impact.Solution.dilating_total
#print axioms Kasumi.Impact.Solution.shearing_total
#print axioms Kasumi.Impact.Solution.dilating_positive
