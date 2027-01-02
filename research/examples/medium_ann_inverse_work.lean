import medium_ann_inverse_bounds

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

/-! The combined heat does not inherit the small determinant.
Errors at the two intermediate traction taps cancel exactly. -/

def recoveredWork (H q u v : ℝ) (f : Dissipation) :=
  f.darcy * H^2 * (Real.log u - Real.log q) +
  2 * f.liquid * H^2 * (1 / q^2 - 1 / u^2) +
  2 * f.solid * H^2 * (1 / u^2 - 1 / v^2)

theorem fit_work {H q m u v : ℝ} (hD : 0 < tapDet H q m u)
    (hV : 0 < viscWeight H u v) (x y z γ s : ℝ) :
    recoveredWork H q u v (fitBands H q m u v x y z γ s) = H * (x + y + z) := by
  have hw (f : Dissipation) : recoveredWork H q u v f =
      H * (f.darcy * darcyWeight H q u + f.liquid * viscWeight H q u +
        f.solid * viscWeight H u v) := by
    unfold recoveredWork darcyWeight viscWeight
    ring
  rw [hw, ← darcy_weight_add H q m u, ← visc_weight_add H q m u]
  dsimp only [fitBands,contrast]
  rw [div_mul_cancel₀ z hV.ne']
  congr 2
  field_simp
  unfold tapDet
  ring

theorem recovered_work {b t L A : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hL : 0 < L) (hA : 0 < A) (ρl ρs G : ℝ) (p : Taps) :
    let q := face b t
    let u := radius b t L
    let v := radius b t (L+A)
    recoveredWork (rate b t) q u v (recoverTaps b t L A ρl ρs G p) =
      rate b t * (p.outer - p.inner - (inertial b t ρl q u + inertial b t ρs u v +
        (potential b t G v - potential b t G u))) := by
  obtain ⟨hH,hq,hm,hu,hv⟩ := ordered_taps hb ht hL hA
  dsimp only [recoverTaps]
  rw [fit_work (tap_det_pos hH hq hm hu) (tap_band hH ((hq.trans hm).trans hu) hv).2.1]
  unfold inertial
  ring

theorem recovered_work_error {b t L A ε : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hL : 0 < L) (hA : 0 < A) (ρl ρs G : ℝ) {p r : Taps}
    (ho : |p.outer - r.outer| ≤ ε) (hi : |p.inner - r.inner| ≤ ε) :
    let work := fun w => recoveredWork (rate b t) (face b t) (radius b t L) (radius b t (L+A))
      (recoverTaps b t L A ρl ρs G w)
    |work p - work r| ≤ 2*ε*rate b t := by
  have hH := (ordered_taps hb ht hL hA).1
  dsimp only
  rw [recovered_work hb ht hL hA, recovered_work hb ht hL hA, ← mul_sub, abs_mul,
    abs_of_pos hH, mul_comm (2*ε)]
  exact mul_le_mul_of_nonneg_left (tap_diff ho hi _) hH.le

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.fit_work
#print axioms Kasumi.FreeBoundary.Medium.Annulus.recovered_work
#print axioms Kasumi.FreeBoundary.Medium.Annulus.recovered_work_error
