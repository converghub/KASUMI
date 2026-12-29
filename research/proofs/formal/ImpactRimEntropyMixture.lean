import ImpactRimEntropyControl

/-! At unit height the two transported temperature factors are two
and four. The summed entropy jump therefore tests a weighted mean of
the two through fluxes. This gives a distinct mixture speed threshold. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

open scoped Topology
variable (r : Rig) (j : Bool) (x : X)

def meanThrough (d : Rail.Drive) (t : ℝ) :=
  (2 * Rail.through d false t + Rail.through d true t) / 3

def mixtureMargin (t : ℝ) :=
  r.d.ν * r.d.α * r.d.V * temperature (Rail.phase r false j) -
    meanThrough r.d t *
      (temperature (Rail.phase r true j) - temperature (Rail.phase r false j))

def mixtureCriticalSlip :=
  meanThrough r.d 0 * (temperature (Rail.phase r true true) -
    temperature (Rail.phase r false true)) /
    (r.d.ν * r.d.α * temperature (Rail.phase r false true))

def mixtureSlip := Rail.slipEntropy r false j x + Rail.slipEntropy r true j x

theorem mean_positive (d : Rail.Drive) (t : ℝ) : 0 < meanThrough d t :=
  div_pos (add_pos (mul_pos zero_lt_two (Rail.through_pos d false t))
    (Rail.through_pos d true t)) (by norm_num)

theorem mean_formula (d : Rail.Drive) (t : ℝ) :
    meanThrough d t = d.ν * d.α^2 / 3 + (1 + d.ξ / 3) * Rail.drift d t ^ 2 := by
  simp [meanThrough,Rail.through,Film.sign]
  ring

theorem mean_bound (d : Rail.Drive) {t : ℝ} (ht : 0 < t) :
    meanThrough d t < meanThrough d 0 := by
  have hd : Rail.drift d t < d.W :=
    mul_lt_of_lt_one_right d.drift (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rw [mean_formula,mean_formula,show Rail.drift d 0 = d.W by simp [Rail.drift]]
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    ((sq_lt_sq₀ (Rail.drift_pos d t).le d.drift.le).mpr hd)
    (add_pos one_pos (div_pos d.exchange (show (0 : ℝ) < 3 by norm_num)))) _

theorem mixture_scale (hy : x 2 = 1) :
    mixtureSlip r j x * (4 * temperature (Rail.phase r false j) *
      temperature (Rail.phase r true j)) = 3 * Rail.density r j * mixtureMargin r j (x 0) := by
  have hl := Rail.slip_entropy_scale r false j x hy
  have hr := Rail.slip_entropy_scale r true j x hy
  rw [show Rail.factor false x = 2 by norm_num [Rail.factor,Film.sign,hy]] at hl
  rw [show Rail.factor true x = 4 by norm_num [Rail.factor,Film.sign,hy]] at hr
  unfold Rail.slipMargin at hl hr
  unfold mixtureSlip mixtureMargin meanThrough
  linear_combination 2 * hl + hr

theorem mixture_sign (hy : x 2 = 1) :
    0 ≤ mixtureSlip r j x ↔ 0 ≤ mixtureMargin r j (x 0) := by
  have hp := mul_pos (mul_pos (show (0 : ℝ) < 4 by norm_num)
    (temperature_pos (Rail.phase r false j))) (temperature_pos (Rail.phase r true j))
  rw [←mul_nonneg_iff_of_pos_right hp,mixture_scale r j x hy,
    mul_nonneg_iff_of_pos_left (mul_pos (by norm_num) (Rail.density_pos r j))]

theorem mixture_critical : mixtureCriticalSlip r ≤ r.d.V ↔ 0 ≤ mixtureMargin r true 0 := by
  rw [mixtureCriticalSlip,mixtureMargin,sub_nonneg,
    div_le_iff₀ (mul_pos (mul_pos r.d.viscosity r.d.shear) (temperature_pos _))]
  ring_nf

theorem mixture_above (hc : mixtureCriticalSlip r ≤ r.d.V)
    (ht : 0 < x 0) (hy : x 2 = 1) : 0 < mixtureSlip r j x := by
  cases j
  · exact add_pos (Rail.upstream_slip_entropy r false x hy) (Rail.upstream_slip_entropy r true x hy)
  rcases le_or_gt (temperature (Rail.phase r true true)) (temperature (Rail.phase r false true))
    with h|h
  · exact add_pos (Rail.slip_entropy_ordered r false true x hy h)
      (Rail.slip_entropy_ordered r true true x hy h)
  have hp := mul_pos (mul_pos (show (0 : ℝ) < 4 by norm_num)
    (temperature_pos (Rail.phase r false true))) (temperature_pos (Rail.phase r true true))
  rw [←mul_pos_iff_of_pos_right hp,mixture_scale r true x hy]
  apply mul_pos (mul_pos (by norm_num) (Rail.density_pos r true))
  rw [mixtureMargin,sub_pos]
  exact (mul_lt_mul_of_pos_right (mean_bound r.d ht) (sub_pos.mpr h)).trans_le
    (sub_nonneg.mp ((mixture_critical r).mp hc))

theorem mixture_below (hc : r.d.V < mixtureCriticalSlip r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : X, z 0 = t → z 2 = 1 → mixtureSlip r true z < 0 := by
  have hn : mixtureMargin r true 0 < 0 :=
    not_le.mp (mt (mixture_critical r).mpr (not_le.mpr hc))
  have h : Continuous (mixtureMargin r true) := by
    unfold mixtureMargin meanThrough Rail.through Rail.drift
    fun_prop
  have hs : ∀ᶠ t : ℝ in 𝓝 0, mixtureMargin r true t < 0 :=
    h.continuousAt.eventually (eventually_lt_nhds hn)
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with t ht
  intro z hz hy
  rwa [←not_le,mixture_sign r true z hy,hz,not_le]

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.mean_positive
#print axioms Kasumi.Impact.Atlas.Rim.mean_formula
#print axioms Kasumi.Impact.Atlas.Rim.mean_bound
#print axioms Kasumi.Impact.Atlas.Rim.mixture_scale
#print axioms Kasumi.Impact.Atlas.Rim.mixture_sign
#print axioms Kasumi.Impact.Atlas.Rim.mixture_critical
#print axioms Kasumi.Impact.Atlas.Rim.mixture_above
#print axioms Kasumi.Impact.Atlas.Rim.mixture_below
