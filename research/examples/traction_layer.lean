import traction_probe
import traction_start
import traction_uniform

/-! A finite-width estimate, before taking any limit. The field multiplying
the bump is tangent to each level. Its gradient can be arbitrary.
The costs on the right refer to the actual material, elastic and volume
measures, without requiring a trace of a volume density. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

variable {m : Motion} {b : Body} {H : Vec → ℝ} {v : Vec → Vec}
  {δ k e c t : ℝ} {a : ℝ → Vec → Vec}

def band (H : Vec → ℝ) (δ : ℝ) := {x : Vec | |H x| ≤ 5*δ}
def strip (H : Vec → ℝ) (p : Vec) (r δ : ℝ) :=
  {x : Vec | x ∈ ball p r ∧ -δ/2 ≤ H x ∧ H x ≤ 0}

theorem band_meas (hH : ContDiff ℝ 1 H) (δ : ℝ) : MeasurableSet (band H δ) :=
  measurableSet_le hH.continuous.abs.measurable measurable_const

theorem strip_meas (hH : ContDiff ℝ 1 H) (p : Vec) (r δ : ℝ) :
    MeasurableSet (strip H p r δ) :=
  measurableSet_ball.inter ((measurableSet_le measurable_const hH.continuous.measurable).inter
    (measurableSet_le hH.continuous.measurable measurable_const))

def cost (H : Vec → ℝ) (δ e : ℝ) : Vec → ℝ :=
  (band H δ).indicator (fun _ => 81*δ*e)

theorem cost_integrable (μ : Measure Vec) [IsFiniteMeasure μ] (hH : ContDiff ℝ 1 H)
    (δ e : ℝ) : Integrable (cost H δ e) μ :=
  (integrable_const _).indicator (band_meas hH δ)

theorem cost_bound (hd : 0 < δ) {x y : Vec} {u : ℝ}
    (hm : |H y - H x| ≤ δ/2) (hu : |u| ≤ e) :
    |bump δ (H y) * u| ≤ cost H δ e x := by
  by_cases h : x ∈ band H δ
  · rw [cost,indicator_of_mem h,abs_mul]
    exact mul_le_mul (amplitude hd _) hu (abs_nonneg _) (by positivity)
  · have ho : 4*δ ≤ |H y| := by
      change ¬ |H x| ≤ 5*δ at h
      have ht := abs_sub_le (H x) (H y) 0
      rw [sub_zero,sub_zero,abs_sub_comm (H x)] at ht
      linarith
    rw [cost,indicator_of_not_mem h,outside hd ho,zero_mul,abs_zero]

theorem cost_total (hH : ContDiff ℝ 1 H) (b : Body) (δ e : ℝ) :
    (∫ x, cost H δ e x ∂b.mass) + (∫ x, cost H δ e x ∂b.shear) +
      (∫ x, cost H δ e x ∂b.vol) =
    (b.mass.real (band H δ) + b.shear.real (band H δ) + b.vol.real (band H δ)) *
      (81*δ*e) := by
  simp only [cost,integral_indicator_const _ (band_meas hH δ),smul_eq_mul,add_mul]

theorem layer_estimate (ha : m.Accelerating b a t) (hm : m.Momentum b c t)
    (hH : ContDiff ℝ 1 H) (hv : ContDiff ℝ 1 v) (ht : ∀ y, trace (outer H v y) = 0)
    (hd : 0 < δ)
    (hmove : ∀ x ∈ b.region, |H (m.pos t x) - H x| ≤ δ/2)
    (hacc : ∀ x ∈ b.region, |pair (a t x) (v (m.pos t x))| ≤ e)
    (hs : ∀ x ∈ b.region, |m.tension v t x| ≤ e)
    (hp : ∀ x ∈ b.region, |m.traction b c v t x| ≤ e)
    {U : Set Vec} (hU : MeasurableSet U)
    (hmain : ∀ᵐ x ∂b.shear, U.indicator (fun _ => k) x ≤
      deriv (bump δ) (H (m.pos t x)) * work (m.F t x) (outer H v (m.pos t x))) :
    b.shear.real U * k ≤
      (b.mass.real (band H δ) + b.shear.real (band H δ) + b.vol.real (band H δ)) *
        (81*δ*e) := by
  let f := layer H v δ
  have hf := layer_smooth hd hH hv
  have hc (μ : Measure Vec) [IsFiniteMeasure μ] := cost_integrable μ hH δ e
  have hai : Integrable (fun x => pair (a t x) (f (m.pos t x))) b.mass :=
    on_compact_integrable b.compact b.mass_inside (Motion.pair_continuity
      (ha.acc.comp (continuous_const.prodMk continuous_id))
      (hf.continuous.comp (ha.pos.comp (continuous_const.prodMk continuous_id))))
  have h1 : -(∫ x, cost H δ e x ∂b.mass) ≤
      ∫ x, pair (a t x) (f (m.pos t x)) ∂b.mass := by
    rw [← integral_neg]
    apply integral_mono_ae (hc _).neg hai
    filter_upwards [b.mass_inside] with x hx
    unfold f
    rw [layer_pair]
    exact (abs_le.mp (cost_bound hd (hmove x hx) (hacc x hx))).1
  have h2 : (∫ x, m.traction b c f t x ∂b.vol) ≤ ∫ x, cost H δ e x ∂b.vol := by
    apply integral_mono_ae (hm f hf).2.1 (hc _)
    filter_upwards [b.vol_inside] with x hx
    have hl : m.traction b c f t x = bump δ (H (m.pos t x)) * m.traction b c v t x := by
      unfold f Motion.traction
      rw [layer_trace hd hH hv _ (ht _),mul_left_comm]
    rw [hl]
    exact (abs_le.mp (cost_bound hd (hmove x hx) (hp x hx))).2
  have hi : Integrable (U.indicator (fun _ => k)) b.shear := (integrable_const _).indicator hU
  have h3 : (∫ x, U.indicator (fun _ => k) x - cost H δ e x ∂b.shear) ≤
      ∫ x, m.tension f t x ∂b.shear := by
    apply integral_mono_ae (hi.sub (hc _)) (hm f hf).1
    filter_upwards [b.shear_inside,hmain] with x hx h
    have hl := (abs_le.mp (cost_bound hd (hmove x hx) (hs x hx))).1
    change U.indicator (fun _ => k) x - cost H δ e x ≤ m.tension (layer H v δ) t x
    rw [Motion.tension,layer_work hd hH hv]
    unfold Motion.tension at hl
    linarith only [hl,h]
  rw [integral_sub hi (hc _),integral_indicator_const _ hU,smul_eq_mul] at h3
  rw [Motion.acceleration_test ha hm (f := f) hf] at h1
  rw [← cost_total hH]
  linarith only [h1,h2,h3]

theorem band_total (b : Body) (U : Set Vec) :
    b.mass.real U + b.shear.real U + b.vol.real U ≤
      (2 + (b.rigidity : ℝ)) * b.mass.real U := by
  have hv : b.vol.real U ≤ b.mass.real U :=
    ENNReal.toReal_mono (measure_ne_top _ _) (b.mass_lower U)
  have hs : b.shear.real U ≤ (b.rigidity : ℝ) * b.mass.real U := by
    have hh : (b.vol.restrict b.solid).real U ≤ b.mass.real U :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.restrict_le_self.trans b.mass_lower) U)
    rw [Body.shear,Measure.real,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.coe_toReal]
    exact mul_le_mul_of_nonneg_left hh b.rigidity.coe_nonneg
  linarith only [hv,hs]

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.band_meas
#print axioms Kasumi.FreeBoundary.Traction.strip_meas
#print axioms Kasumi.FreeBoundary.Traction.cost_integrable
#print axioms Kasumi.FreeBoundary.Traction.cost_bound
#print axioms Kasumi.FreeBoundary.Traction.cost_total
#print axioms Kasumi.FreeBoundary.Traction.layer_estimate
#print axioms Kasumi.FreeBoundary.Traction.band_total
