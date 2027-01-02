import medium_vf_shock_measure

/-! Entropy in units of unit specific heat at constant volume.
For this gas the temperature is e and the specific entropy is log(v e)
up to an additive constant. The entropy flux has its own jump. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
open Filter MeasureTheory
open scoped Topology

def entropyMass (M : ℝ) := M * Real.log (adiabatic M (down M) / adiabatic M 1)

variable {M κ v B : ℝ} {φ : ℝ → ℝ}

theorem internalE_pos (M : ℝ) (hu : v ≤ 1) : 0 < internalE M v := by
  have := sub_nonneg.mpr hu
  unfold internalE
  positivity

theorem adiabatic_pos (M : ℝ) (hv : 0 < v) (hu : v ≤ 1) : 0 < adiabatic M v :=
  mul_pos hv (internalE_pos M hu)

theorem profile_adiabatic_pos (hM : 1 < M) (κ r : ℝ) :
    0 < adiabatic M (vol M κ r) :=
  adiabatic_pos M (vol_pos hM κ r) (vol_bounds hM κ r).2.le

theorem entropyMass_pos (hM : 1 < M) : 0 < entropyMass M := by
  obtain ⟨ha,hb⟩ := heat_gap hM le_rfl le_rfl (down_lt hM)
  apply mul_pos (one_pos.trans hM)
  apply Real.log_pos
  rw [lt_div_iff₀ (adiabatic_pos M one_pos le_rfl),one_mul]
  have h := (lt_div_iff₀ (down_pos hM)).mp (ha.trans hb)
  rwa [zero_mul,sub_pos] at h

theorem entropy_rate (hM : 1 < M) (hκ : 0 < κ) (r : ℝ) :
    HasDerivAt (fun s => Real.log (adiabatic M (vol M κ s)))
      (κ * slope M κ r ^ 2 / adiabatic M (vol M κ r)) r :=
  (heating_rate hM hκ r).log (profile_adiabatic_pos hM κ r).ne'

theorem entropy_density (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) :
    spatialDensity hM κ (adiabatic M) x = κ * dil hM hκ x ^ 2 / internalE M (sp hM hκ x) := by
  rw [spatialDensity,dif_pos hκ,adiabatic,mul_comm (sp hM hκ x),mul_div_mul_right _ _
    (sp_pos hM hκ x).ne']

theorem entropy_density_pos (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) :
    0 < spatialDensity hM κ (adiabatic M) x := by
  have hd : dil hM hκ x < 0 :=
    div_neg_of_neg_of_pos (slope_neg hM hκ _) (sp_pos hM hκ x)
  rw [entropy_density hM hκ]
  exact div_pos (mul_pos hκ (sq_pos_of_ne_zero hd.ne))
    (internalE_pos M (vol_bounds hM κ _).2.le)

/-- In the shock frame the spatial derivative of the entropy flux
equals the heat dissipated per unit volume divided by temperature. -/
theorem spatial_entropy_rate (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) :
    HasDerivAt (fun y => M * Real.log (adiabatic M (sp hM hκ y)))
      (spatialDensity hM κ (adiabatic M) x) x := by
  refine (((entropy_rate hM hκ _).comp x (travel_rate hM hκ x)).const_mul M).congr_deriv ?_
  have hm := one_pos.trans hM
  have hv := vol_pos hM κ (travel hM hκ x)
  have ha := profile_adiabatic_pos hM κ (travel hM hκ x)
  rw [spatialDensity,dif_pos hκ]
  unfold dil sp
  field_simp
  ring

theorem entropy_continuous (hM : 1 < M) (hκ : 0 < κ) :
    Continuous (materialDensity M κ (adiabatic M)) := by
  have hc : Continuous (fun r => adiabatic M (vol M κ r)) :=
    continuous_iff_continuousAt.mpr (fun r => (heating_rate hM hκ r).continuousAt)
  exact continuous_const.mul ((heat_continuous hM hκ).div hc
    (fun r => (profile_adiabatic_pos hM κ r).ne'))

theorem entropy_interval (hM : 1 < M) (hκ : 0 < κ) (s t : ℝ) :
    (∫ r in s..t, materialDensity M κ (adiabatic M) r) =
      M * Real.log (adiabatic M (vol M κ t)) - M * Real.log (adiabatic M (vol M κ s)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => (entropy_rate hM hκ r).const_mul M)
    ((entropy_continuous hM hκ).intervalIntegrable s t)

theorem entropy_integral (hM : 1 < M) (hκ : 0 < κ) :
    Integrable (materialDensity M κ (adiabatic M)) ∧
    (∫ r, materialDensity M κ (adiabatic M) r) = entropyMass M := by
  have ha := adiabatic_pos M one_pos le_rfl
  have hb := adiabatic_pos M (down_pos hM) (down_lt hM).le
  have a := ((adiabatic_rate hM _).continuousAt.tendsto.comp
    ((upstream_vol hM hκ).comp tendsto_neg_atTop_atBot)).log ha.ne'
  have b := ((adiabatic_rate hM _).continuousAt.tendsto.comp (downstream_vol hM hκ)).log hb.ne'
  apply total_of_limit (entropy_continuous hM hκ) (fun r =>
    mul_nonneg (one_pos.trans hM).le (div_nonneg (by positivity)
      (profile_adiabatic_pos hM κ r).le))
  rw [entropyMass,Real.log_div hb.ne' ha.ne',mul_sub]
  exact ((b.const_mul M).sub (a.const_mul M)).congr fun T =>
    (entropy_interval hM hκ (-T) T).symm

theorem spatial_entropy_integral (hM : 1 < M) (hκ : 0 < κ) :
    Integrable (spatialDensity hM κ (adiabatic M)) ∧
    (∫ x, spatialDensity hM κ (adiabatic M) x) = entropyMass M := by
  have h : (∫ x, spatialDensity hM κ (adiabatic M) x) = entropyMass M := by
    simpa only [one_mul,(entropy_integral hM hκ).2] using
      spatial_change hM hκ (fun _ => 1) (adiabatic M)
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (entropyMass_pos hM).ne'),h⟩

theorem entropy_test_integrable (hM : 1 < M) (hκ : 0 < κ) (hc : Continuous φ)
    (hb : ∀ x, |φ x| ≤ B) :
    Integrable (fun x => φ x * spatialDensity hM κ (adiabatic M) x) :=
  (spatial_entropy_integral hM hκ).1.bdd_mul hc.aestronglyMeasurable
    ⟨B,by simpa only [Real.norm_eq_abs] using hb⟩

theorem entropy_delta (hM : 1 < M) (hc : Continuous φ) (hb : ∀ x, |φ x| ≤ B) :
    Tendsto (fun κ => ∫ x, φ x * spatialDensity hM κ (adiabatic M) x)
      (𝓝[>] 0) (𝓝 (φ 0 * entropyMass M)) := by
  have hx : Continuous (position M 1) := continuous_iff_continuousAt.mpr
    (fun r => (position_rate hM one_pos r).continuousAt)
  obtain ⟨hi,hm⟩ := entropy_integral hM one_pos
  rw [← hm]
  refine (test_limit hi hx hc hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  rw [spatial_change hM hκ,rescale_test M hκ φ (adiabatic M) (X := position M)
    (position_scale M hκ)]

theorem entropy_tail (hM : 1 < M) : entropyMass M = M * Real.log (Driven.tailK M) := by
  obtain ⟨hr,_,hp⟩ := down_data hM
  have hd := down_pos hM
  have hu : adiabatic M 1 = 1/2 := by norm_num [adiabatic,internalE]
  rw [entropyMass,Driven.tailK,← hr,← hp,gasP,hu]
  congr 2
  field_simp
  exact mul_comm _ _

theorem gas_entropy {t R K : ℝ} (ht : 0 < t) (hr : 0 < R) (hk : 0 < K) (u Y : ℝ) :
    StiffPhase.s Reaction.pistonGas
      (NormalTrace.localState Reaction.normal (Driven.gasState t R u K Y)) =
        Real.log K - Real.log 2 := by
  have h : 0 < t ∧ 0 < R ∧ 0 < K := ⟨ht,hr,hk⟩
  simp only [Driven.gasState,dif_pos h,StiffPhase.s,Reaction.pistonGas,
    NormalTrace.localState,Jump.Gas.s]
  rw [Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hk.ne',
    Real.log_mul (by positivity) hr.ne',Real.log_pow,Real.log_pow,Real.log_pow]
  norm_num
  ring

/-- In the moving sharp-front variables the mass flux scales as t³.
The transverse velocity and the front location cancel from the jump. -/
theorem entropy_flux_match (hM : 1 < M) {t : ℝ} (ht : 0 < t) (a Y : ℝ) :
    FrontHeat.entropyFlux Reaction.pistonGas Reaction.normal (2*a*t) (Driven.postShock M a t Y) -
      FrontHeat.entropyFlux Reaction.pistonGas Reaction.normal (2*a*t) (Driven.preShock M a t Y) =
        t^3 * entropyMass M := by
  have hj := Driven.jump hM ht a Y
  rw [FrontHeat.entropyFlux,FrontHeat.entropyFlux,← hj.admissible.1.mass,hj.massFlux,
    Driven.postShock,Driven.preShock,
    gas_entropy ht (one_pos.trans (Driven.ratio_gt hM)) (Driven.tailK_pos hM),
    gas_entropy ht one_pos one_pos,Real.log_one,entropy_tail hM]
  ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.internalE_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.adiabatic_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.profile_adiabatic_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropyMass_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_density
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_density_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.spatial_entropy_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_interval
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.spatial_entropy_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_test_integrable
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_delta
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_tail
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.gas_entropy
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.entropy_flux_match
