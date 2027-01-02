import medium_vf_shock_limit
import medium_vf_shear
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Two weak limits. Use the current specific volume (id) to measure
local heating and the downstream volume (constant) to recover the sharp
jump. Both quantities are evaluated on the same viscous solution. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
open Filter MeasureTheory Set
open scoped Topology

variable {M κ B : ℝ} {φ : ℝ → ℝ}

def materialDensity (M κ : ℝ) (w : ℝ → ℝ) (r : ℝ) :=
  M * (κ * slope M κ r ^ 2 / w (vol M κ r))

/-- Extended by zero outside positive viscosities for the one-sided limit. -/
def spatialDensity (hM : 1 < M) (κ : ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  if hκ : 0 < κ then κ * dil hM hκ x ^ 2 * sp hM hκ x / w (sp hM hκ x) else 0

theorem density_laws (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) :
    spatialDensity hM κ id x = κ * dil hM hκ x ^ 2 ∧
    spatialDensity hM κ (fun _ => down M) x = κ * dil hM hκ x ^ 2 * sp hM hκ x / down M := by
  simp only [spatialDensity,dif_pos hκ,id_eq,mul_div_cancel_right₀ _ (sp_pos hM hκ x).ne',
    and_self]

theorem position_bound (hM : 1 < M) (κ r : ℝ) : |position M κ r| ≤ M*|r| := by
  have hm := one_pos.trans hM
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => M * vol M κ t) (a := 0) (b := r) (C := M) (fun t _ => by
      rw [Real.norm_eq_abs,abs_of_pos (mul_pos hm (vol_pos hM κ t))]
      exact mul_le_of_le_one_right hm.le (vol_bounds hM κ t).2.le)
  simpa only [Real.norm_eq_abs,sub_zero,position] using h

theorem vol_scale (M : ℝ) (hκ : 0 < κ) (r : ℝ) : vol M κ (κ*r) = vol M 1 r := by
  rw [vol,vol,div_one,← mul_assoc,div_mul_cancel₀ _ hκ.ne']

theorem position_scale (M : ℝ) (hκ : 0 < κ) (r : ℝ) :
    position M κ (κ*r) = κ * position M 1 r := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := r)
    (fun t => M * vol M κ t) κ
  simpa only [smul_eq_mul,vol_scale M hκ,mul_zero] using h.symm

theorem spatial_change (hM : 1 < M) (hκ : 0 < κ) (φ w : ℝ → ℝ) :
    (∫ x, φ x * spatialDensity hM κ w x) =
      ∫ r, φ (position M κ r) * materialDensity M κ w r := by
  obtain ⟨hm,hs⟩ := position_bijective hM hκ
  have h := integral_image_eq_integral_abs_deriv_smul (f := position M κ)
    (f' := fun r => M*vol M κ r) MeasurableSet.univ
    (fun r _ => (position_rate hM hκ r).hasDerivWithinAt) hm.injective.injOn
    (fun x => φ x * spatialDensity hM κ w x)
  rw [image_univ,hs.range_eq,Measure.restrict_univ] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hv := vol_pos hM κ r
  simp only [smul_eq_mul,abs_of_pos (mul_pos (one_pos.trans hM) hv),
    spatialDensity,dif_pos hκ,dil,sp,travel_at hM hκ,materialDensity]
  by_cases hw : w (vol M κ r) = 0
  · simp [hw]
  field_simp
  ring

theorem rescale_test (M : ℝ) (hκ : 0 < κ) (φ w : ℝ → ℝ) {X : ℝ → ℝ → ℝ}
    (hx : ∀ r, X κ (κ*r) = κ*X 1 r) :
    (∫ r, φ (X κ r) * materialDensity M κ w r) =
      ∫ r, φ (κ * X 1 r) * materialDensity M 1 w r := by
  have h := Measure.integral_comp_mul_left (fun t => φ (X κ t) * materialDensity M κ w t) κ
  rw [abs_of_pos (inv_pos.mpr hκ),smul_eq_mul] at h
  rw [← mul_inv_cancel_left₀ hκ.ne' (∫ r, φ (X κ r) * materialDensity M κ w r),
    ← h,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [hx,materialDensity,slope,vol_scale M hκ,div_one,one_mul]
  by_cases hw : w (vol M 1 r) = 0
  · simp [hw]
  field_simp
  ring

theorem test_limit {f X : ℝ → ℝ} (hf : Integrable f) (hx : Continuous X)
    (hc : Continuous φ) (hb : ∀ x, |φ x| ≤ B) :
    Tendsto (fun κ : ℝ => ∫ r, φ (κ * X r) * f r) (𝓝[>] 0) (𝓝 (φ 0 * ∫ r, f r)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun r => B * ‖f r‖) ?_ ?_
    (hf.norm.const_mul B) ?_
  · exact Eventually.of_forall fun κ =>
      (hc.comp (continuous_const.mul hx)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · refine Eventually.of_forall fun κ => Eventually.of_forall fun r => ?_
    rw [norm_mul,Real.norm_eq_abs (φ _)]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  · refine Eventually.of_forall fun r => ?_
    have h : Tendsto (fun κ : ℝ => κ * X r) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using
        (show Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const (X r)
    exact (hc.continuousAt.tendsto.comp h).mul_const _

theorem material_masses (hM : 1 < M) (hκ : 0 < κ) :
    (∫ r, materialDensity M κ id r) = bulkPower M ∧
    (∫ r, materialDensity M κ (fun _ => down M) r) = Reaction.heat (incident M) := by
  obtain ⟨_,_,hr,hl⟩ := whole_layer hM hκ
  unfold materialDensity
  constructor
  · rw [integral_const_mul]
    exact hl
  · rw [integral_const_mul,integral_div,← mul_div_assoc]
    exact hr

theorem spatial_masses (hM : 1 < M) (hκ : 0 < κ) :
    (∫ x, spatialDensity hM κ id x) = bulkPower M ∧
    (∫ x, spatialDensity hM κ (fun _ => down M) x) = Reaction.heat (incident M) := by
  have h (w : ℝ → ℝ) :
      (∫ x, spatialDensity hM κ w x) = ∫ r, materialDensity M κ w r := by
    simpa only [one_mul] using spatial_change hM hκ (fun _ => 1) w
  rw [h,h]
  exact material_masses hM hκ

theorem test_integrable (hM : 1 < M) (hκ : 0 < κ) (hc : Continuous φ)
    (hb : ∀ x, |φ x| ≤ B) :
    Integrable (fun x => φ x * materialDensity M κ id x) ∧
    Integrable (fun x => φ x * materialDensity M κ (fun _ => down M) x) ∧
    Integrable (fun x => φ x * spatialDensity hM κ id x) ∧
    Integrable (fun x => φ x * spatialDensity hM κ (fun _ => down M) x) := by
  have h (f : ℝ → ℝ) (hp : 0 < ∫ x, f x) : Integrable (fun x => φ x * f x) :=
    (Integrable.of_integral_ne_zero hp.ne').bdd_mul hc.aestronglyMeasurable
      ⟨B, by simpa only [Real.norm_eq_abs] using hb⟩
  obtain ⟨hl,hr⟩ := material_masses hM hκ
  obtain ⟨hl',hr'⟩ := spatial_masses hM hκ
  obtain ⟨hp,hq⟩ := bulk_strict hM
  exact ⟨h _ (hl.symm ▸ hp),h _ (hr.symm ▸ hp.trans hq),
    h _ (hl'.symm ▸ hp),h _ (hr'.symm ▸ hp.trans hq)⟩

theorem observed_deltas (hM : 1 < M) (hc : Continuous φ) (hb : ∀ x, |φ x| ≤ B)
    {X : ℝ → ℝ → ℝ} (hx : Continuous (X 1))
    (hs : ∀ κ : ℝ, 0 < κ → ∀ r, X κ (κ*r) = κ*X 1 r) :
    Tendsto (fun κ => ∫ r, φ (X κ r) * materialDensity M κ id r)
      (𝓝[>] 0) (𝓝 (φ 0 * bulkPower M)) ∧
    Tendsto (fun κ => ∫ r, φ (X κ r) * materialDensity M κ (fun _ => down M) r)
      (𝓝[>] 0) (𝓝 (φ 0 * Reaction.heat (incident M))) := by
  obtain ⟨hi,hj,_⟩ := whole_layer hM one_pos
  obtain ⟨hl,hr⟩ := material_masses hM one_pos
  rw [← hl,← hr]
  constructor
  · have h : Integrable (materialDensity M 1 id) := hj.const_mul M
    refine (test_limit h hx hc hb).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (rescale_test M hκ φ id (X := X) (hs κ hκ)).symm
  · have h : Integrable (materialDensity M 1 (fun _ => down M)) :=
      (hi.div_const (down M)).const_mul M
    refine (test_limit h hx hc hb).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (rescale_test M hκ φ (fun _ => down M) (X := X) (hs κ hκ)).symm

/-- Weak convergence against every bounded continuous function of material time. -/
theorem material_deltas (hM : 1 < M) (hc : Continuous φ) (hb : ∀ x, |φ x| ≤ B) :
    Tendsto (fun κ => ∫ r, φ r * (M * (κ * slope M κ r ^ 2 / vol M κ r)))
      (𝓝[>] 0) (𝓝 (φ 0 * bulkPower M)) ∧
    Tendsto (fun κ => ∫ r, φ r * (M * (κ * slope M κ r ^ 2 / down M)))
      (𝓝[>] 0) (𝓝 (φ 0 * Reaction.heat (incident M))) :=
  observed_deltas hM hc hb (X := fun _ => id) continuous_id (fun _ _ _ => rfl)

/-- The same two masses concentrate at the spatial origin in the shock frame. -/
theorem spatial_deltas (hM : 1 < M) (hc : Continuous φ) (hb : ∀ x, |φ x| ≤ B) :
    Tendsto (fun κ => ∫ x, φ x * spatialDensity hM κ id x)
      (𝓝[>] 0) (𝓝 (φ 0 * bulkPower M)) ∧
    Tendsto (fun κ => ∫ x, φ x * spatialDensity hM κ (fun _ => down M) x)
      (𝓝[>] 0) (𝓝 (φ 0 * Reaction.heat (incident M))) := by
  have hx : Continuous (position M 1) := continuous_iff_continuousAt.mpr
    (fun r => (position_rate hM one_pos r).continuousAt)
  obtain ⟨hl,hr⟩ := observed_deltas hM hc hb (X := position M) hx
    (fun _ hκ => position_scale M hκ)
  constructor
  · refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (spatial_change hM hκ φ id).symm
  · refine hr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (spatial_change hM hκ φ (fun _ => down M)).symm

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.density_laws
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.position_bound
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.vol_scale
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.position_scale
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.spatial_change
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.rescale_test
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.test_limit
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.material_masses
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.spatial_masses
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.test_integrable
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.observed_deltas
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.material_deltas
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.spatial_deltas
