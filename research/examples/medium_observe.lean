import medium_inertia

/-! The physical mass alone controls the velocity norm in finite dimensions
precisely when no nonzero velocity vanishes on the material region. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled MeasureTheory Metric
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Visible (L : Kernel H) (b : Body) : Prop :=
  ∀ v : H, (∀ x ∈ b.region, displ L v x = 0) → v = 0

theorem visible_of_mass_floor (L : Kernel H) (b : Body) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : H, c * ‖v‖^2 ≤ massForm L b v v - ⟪v,v⟫) : Visible L b := by
  intro v hv
  have hz : massForm L b v v - ⟪v,v⟫ = 0 := by
    rw [massForm, add_sub_cancel_left]
    apply integral_eq_zero_of_ae
    filter_upwards [b.mass_inside] with x hx
    simp [hv x hx]
  by_contra hn
  exact (not_lt_of_ge ((h v).trans hz.le))
    (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)))

theorem mass_floor_of_visible [FiniteDimensional ℝ H] (L : Kernel H) (b : Body)
    (h : Visible L b) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : H, c * ‖v‖^2 ≤ massForm L b v v - ⟪v,v⟫ := by
  let A := massOp L b - hilbertPair
  have ha (v : H) : A v v = massForm L b v v - ⟪v,v⟫ := by
    simp only [A, ContinuousLinearMap.sub_apply, massOp_apply]
    rfl
  have hp : ∀ v ∈ sphere (0 : H) 1, 0 < A v v := by
    intro v hv
    rw [ha, sub_pos, real_inner_self_eq_norm_sq]
    refine lt_of_le_of_ne (mass_lower L b v) ?_
    intro he
    have hz : ∫ x, sq (displ L v x) ∂b.mass = 0 := by
      linarith only [mass_energy L b v, he]
    have hd : Continuous (displ L v) :=
      continuous_pi fun i => (L.smooth i).continuous.inner continuous_const
    have hs := Motion.sq_c1.continuous.comp hd
    rw [integral_eq_zero_iff_of_nonneg (fun _ => Motion.sq_pos _) (mass_integrable b hs)] at hz
    have hv0 := h v fun x hx => (Motion.sq_eq_zero _).mp
      (b.detect hs.continuousOn continuousOn_const hz hx)
    simp [hv0] at hv
  -- This compactness lemma also covers the empty sphere in dimension zero.
  have hcont : Continuous (fun v => A v v) := A.continuous.clm_apply continuous_id
  obtain ⟨c, hc, hmin⟩ := (isCompact_sphere (0 : H) 1).exists_forall_le' hcont.continuousOn hp
  refine ⟨c, hc, fun v => ?_⟩
  rw [← ha]
  by_cases hv : v = 0
  · simp [hv]
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0 : H) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)
  have hu' : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
  calc
    _ ≤ A u u * ‖v‖^2 := mul_le_mul_of_nonneg_right (hmin u hu) (sq_nonneg _)
    _ = A (‖v‖ • u) (‖v‖ • u) := by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [hu']

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.visible_of_mass_floor
#print axioms Kasumi.FreeBoundary.Medium.mass_floor_of_visible
