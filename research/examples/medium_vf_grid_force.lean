import medium_vf_grid_model

/-! The thermodynamic pressure and the effective pressure are right-endpoint
values. The viscous term is spatially uniform, so the interior pressure
difference is exact and the outermost value coincides with the wall stress. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial

variable (n : ℕ) {d : LoadModel} {c κ : ℝ} (hd : ShellPositive d) (hb : 0 < d.b)
  (hc : 0 < c) (hk : 0 ≤ κ)

theorem sample_therm (c a κ t : ℝ) (i : Fin (n+1)) :
    therm (sample n c a κ t) i = invariant c a κ t (node i) / (scale c t)^2 := by
  rw [therm, sample_v, mul_pow]
  change invariant c a κ t (node i) * (step n)^2 / _ = _
  rw [mul_comm ((step n)^2), mul_div_mul_right _ _ (pow_pos (step_pos n) 2).ne']

theorem sample_pressure (a t : ℝ) (i : Fin (n+1)) :
    pressure (model n hd hb hc hk a) (sample n c a κ t) i =
      effective c a κ t (node i) := by
  rw [pressure, sample_therm, sample_d, sample_v, effective]
  change _ - κ * (step n * (2*c*t)) / _ = _
  rw [mul_left_comm κ, mul_div_mul_left _ _ (step_pos n).ne']

theorem sample_force (a t : ℝ) (i : Fin (n+1)) (hi : i ≠ Fin.last n) :
    force (pressure (model n hd hb hc hk a) (sample n c a κ t)) i =
      c * step n / (scale c t)^2 := by
  have hj : i.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => hi (Fin.ext e))
  rw [force, dif_pos hj, sample_pressure, sample_pressure]
  simp only [effective, invariant, node, Nat.cast_add, Nat.cast_one]
  ring

theorem sample_accel (a t : ℝ) (i : Fin (n+1)) :
    accel (model n hd hb hc hk a) (sample n c a κ t) i = 2*c*node i := by
  by_cases hi : i = Fin.last n
  · subst i
    rw [accel, if_pos rfl, sample_pressure, sample_q, sample_h, node_last]
    change (effective c a κ t (1/2) - exterior d c a κ t -
      resistance d (scale c t) (c*t)) / loadMass d (scale c t) = _
    rw [exterior, sub_sub_cancel, add_sub_cancel_right,
      mul_div_cancel_left₀ _ (hd.mass (scale_pos hc t)).ne']
    ring
  have hm : (model n hd hb hc hk a).m i = step n := if_neg hi
  rw [accel, if_neg hi, sample_force n hd hb hc hk a t i hi, hm]
  have hv := (scale_pos hc t).ne'
  have hx := (node_pos i).ne'
  have hs := (step_pos n).ne'
  simp only [H, Q, sample]
  field_simp
  unfold scale
  ring

theorem sample_cell_heat (a t : ℝ) (i : Fin (n+1)) :
    (model n hd hb hc hk a).κ i * D (sample n c a κ t) i ^ 2 / V (sample n c a κ t) i =
      step n * (κ * (2*c*t)^2 / scale c t) := by
  rw [sample_d, sample_v]
  change κ * _ / _ = _
  have hv := (scale_pos hc t).ne'
  have hs := (step_pos n).ne'
  field_simp
  ring

theorem sample_heat (a t : ℝ) :
    heatBulk (model n hd hb hc hk a) (sample n c a κ t) =
      κ * (2*c*t)^2 / (2 * scale c t) := by
  simp only [heatBulk, sample_cell_heat, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, show ((n:ℝ)+1)*step n = 1/2 from node_last n]
  ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_therm
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_pressure
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_force
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_accel
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_cell_heat
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_heat
