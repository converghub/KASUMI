import medium_vf_shock_heat
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Heat per unit area per unit time in the shock frame is the heat
received per unit mass multiplied by the mass flux M. The two limits
below use material time and positive bulk viscosity, respectively. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
open Filter MeasureTheory
open scoped Topology

def bulkPower (M : ℝ) := M * (bulkPrimitive M (down M) - bulkPrimitive M 1)

variable {M κ : ℝ}

theorem bulk_formula (M : ℝ) :
    bulkPower M = 3*M^3/2 * ((1-(down M)^2)/2 + down M*Real.log (down M)) := by
  unfold bulkPower bulkPrimitive
  rw [Real.log_one]
  ring

theorem bulk_strict (hM : 1 < M) :
    0 < bulkPower M ∧ bulkPower M < Reaction.heat (incident M) := by
  have hp := one_pos.trans hM
  obtain ⟨h,h'⟩ := heat_gap hM le_rfl le_rfl (down_lt hM)
  rw [← recorded_heat hM,mul_div_assoc]
  exact ⟨mul_pos hp h,mul_lt_mul_of_pos_left h' hp⟩

/-- This also permits the endpoints and viscosity to vary together. -/
theorem layer_limits {ι : Type*} {l : Filter ι} {ν a b : ι → ℝ} (hM : 1 < M)
    (hν : ∀ᶠ i in l, 0 < ν i)
    (ha : Tendsto (fun i => vol M (ν i) (a i)) l (𝓝 1))
    (hb : Tendsto (fun i => vol M (ν i) (b i)) l (𝓝 (down M))) :
    Tendsto (fun i => ∫ r in a i..b i, ν i * slope M (ν i) r ^ 2)
      l (𝓝 (adiabatic M (down M) - adiabatic M 1)) ∧
    Tendsto (fun i => ∫ r in a i..b i, ν i * slope M (ν i) r ^ 2 / vol M (ν i) r)
      l (𝓝 (bulkPrimitive M (down M) - bulkPrimitive M 1)) := by
  constructor
  · refine (((adiabatic_rate hM _).continuousAt.tendsto.comp hb).sub
      ((adiabatic_rate hM _).continuousAt.tendsto.comp ha)).congr' ?_
    filter_upwards [hν] with i hi
    exact (heating_interval hM hi _ _).symm
  · refine (((bulk_rate M (down_pos hM)).continuousAt.tendsto.comp hb).sub
      ((bulk_rate M one_pos).continuousAt.tendsto.comp ha)).congr' ?_
    filter_upwards [hν] with i hi
    exact (bulk_interval hM hi _ _).symm

theorem long_time (hM : 1 < M) (hκ : 0 < κ) :
    Tendsto (fun T => ∫ r in -T..T, κ * slope M κ r ^ 2)
      atTop (𝓝 (adiabatic M (down M) - adiabatic M 1)) ∧
    Tendsto (fun T => ∫ r in -T..T, κ * slope M κ r ^ 2 / vol M κ r)
      atTop (𝓝 (bulkPrimitive M (down M) - bulkPrimitive M 1)) :=
  layer_limits (ν := fun _ : ℝ => κ) (a := fun T => -T) (b := id) hM
    (Eventually.of_forall fun _ => hκ)
    ((upstream_vol hM hκ).comp tendsto_neg_atTop_atBot) (downstream_vol hM hκ)

theorem total_of_limit {f : ℝ → ℝ} {I : ℝ} (hc : Continuous f) (hp : ∀ t, 0 ≤ f t)
    (h : Tendsto (fun T => ∫ r in -T..T, f r) atTop (𝓝 I)) :
    Integrable f ∧ (∫ r, f r) = I := by
  have hi : Integrable f := by
    refine integrable_of_intervalIntegral_norm_tendsto I
      (fun _ => hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hp _),id_eq] using h
  exact ⟨hi,tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) h⟩

theorem whole_layer (hM : 1 < M) (hκ : 0 < κ) :
    Integrable (fun r => κ * slope M κ r ^ 2) ∧
    Integrable (fun r => κ * slope M κ r ^ 2 / vol M κ r) ∧
    M * (∫ r, κ * slope M κ r ^ 2) / down M = Reaction.heat (incident M) ∧
    M * (∫ r, κ * slope M κ r ^ 2 / vol M κ r) = bulkPower M := by
  obtain ⟨ha,hb⟩ := long_time hM hκ
  have hc := heat_continuous hM hκ
  have hv : Continuous (vol M κ) := continuous_iff_continuousAt.mpr
    fun r => (vol_rate hM hκ r).continuousAt
  obtain ⟨hi,hj⟩ := total_of_limit hc (fun r => by positivity) ha
  obtain ⟨hi',hj'⟩ := total_of_limit (f := fun r => κ * slope M κ r ^ 2 / vol M κ r)
    (hc.div hv (fun r => (vol_pos hM κ r).ne'))
    (fun r => div_nonneg (by positivity) (vol_pos hM κ r).le) hb
  rw [hj,hj']
  exact ⟨hi,hi',recorded_heat hM,rfl⟩

/-- Every fixed window straddling the centre contains the full limiting
heat. The difference from the sharp-jump accounting stays positive. -/
theorem vanishing_viscosity (hM : 1 < M) {s t : ℝ} (hs : s < 0) (ht : 0 < t) :
    Tendsto (fun κ => M * (∫ r in s..t, κ * slope M κ r ^ 2) / down M)
      (𝓝[>] 0) (𝓝 (Reaction.heat (incident M))) ∧
    Tendsto (fun κ => M * (∫ r in s..t, κ * slope M κ r ^ 2 / vol M κ r))
      (𝓝[>] 0) (𝓝 (bulkPower M)) ∧
    0 < bulkPower M ∧ bulkPower M < Reaction.heat (incident M) := by
  have he (κ t : ℝ) : vol M 1 (t*κ⁻¹) = vol M κ t := by
    unfold vol
    rw [div_one,div_eq_mul_inv (M^2-1) κ,mul_assoc,mul_comm κ⁻¹ t]
  have ha := (upstream_vol hM one_pos).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hs)
  have hb := (downstream_vol hM one_pos).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop ht)
  obtain ⟨h₁,h₂⟩ := layer_limits (ν := id) (a := fun _ => s) (b := fun _ => t) hM
    (self_mem_nhdsWithin) (ha.congr (fun κ => he κ s)) (hb.congr (fun κ => he κ t))
  refine ⟨?_,h₂.const_mul M,bulk_strict hM⟩
  rw [← recorded_heat hM]
  exact (h₁.const_mul M).div_const _

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.bulk_formula
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.bulk_strict
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.layer_limits
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.long_time
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.total_of_limit
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.whole_layer
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.vanishing_viscosity
