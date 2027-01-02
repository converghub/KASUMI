import medium_ann_material

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

/-! Distinct radial dependencies permit a single-time inversion.
For any two successive bands, 4 * drag weight / viscosity weight
lies strictly between the squared end radii. -/

def darcyWeight (H i j : ℝ) := H * (Real.log j - Real.log i)
def viscWeight (H i j : ℝ) := 2 * H * (1 / i^2 - 1 / j^2)
def tapDet (H q m u : ℝ) :=
  viscWeight H q m * darcyWeight H m u - viscWeight H m u * darcyWeight H q m

theorem tap_band {H i j : ℝ} (hH : 0 < H) (hi : 0 < i) (hij : i < j) :
    0 < darcyWeight H i j ∧ 0 < viscWeight H i j ∧
    i^2 * viscWeight H i j < 4 * darcyWeight H i j ∧
    4 * darcyWeight H i j < j^2 * viscWeight H i j := by
  have hj := hi.trans hij
  have hs : i^2 < j^2 := by nlinarith
  have hu := Real.log_lt_sub_one_of_pos (show 0 < j^2/i^2 by positivity)
    ((one_lt_div (sq_pos_of_pos hi)).mpr hs).ne'
  have hl := Real.log_lt_sub_one_of_pos (show 0 < i^2/j^2 by positivity)
    ((div_lt_one (sq_pos_of_pos hj)).mpr hs).ne
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_ofNat] at hu hl
  rw [show j^2/i^2 - 1 = j^2 * (1/i^2 - 1/j^2) by field_simp; ring] at hu
  rw [show i^2/j^2 - 1 = -(i^2 * (1/i^2 - 1/j^2)) by field_simp; ring] at hl
  unfold darcyWeight viscWeight
  exact ⟨mul_pos hH (sub_pos.mpr (Real.log_lt_log hi hij)),
    mul_pos (by positivity) (sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hi) hs)),
    by linarith only [mul_lt_mul_of_pos_left hl hH],
    by linarith only [mul_lt_mul_of_pos_left hu hH]⟩

theorem tap_det_pos {H q m u : ℝ} (hH : 0 < H) (hq : 0 < q) (hm : q < m) (hu : m < u) :
    0 < tapDet H q m u := by
  obtain ⟨_, h₁, _, hr⟩ := tap_band hH hq hm
  obtain ⟨_, h₂, hl, _⟩ := tap_band hH (hq.trans hm) hu
  unfold tapDet
  linarith only [mul_lt_mul_of_pos_left hl h₁, mul_lt_mul_of_pos_left hr h₂]

theorem ordered_taps {b t L A : ℝ} (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A) :
    0 < rate b t ∧ 0 < face b t ∧ face b t < radius b t (L/2) ∧
    radius b t (L/2) < radius b t L ∧ radius b t L < radius b t (L+A) := by
  refine ⟨by unfold rate; positivity, face_pos hb ht, ?_, ?_, ?_⟩
  · have h := radius_pos hb ht (show 0 ≤ L / 2 by positivity)
    nlinarith [radius_sq b t (show 0 ≤ L/2 by positivity)]
  · have h := radius_pos hb ht hL.le
    nlinarith [radius_sq b t (show 0 ≤ L/2 by positivity), radius_sq b t hL.le]
  · have h := radius_pos hb ht (add_pos hL hA).le
    nlinarith [radius_sq b t hL.le, radius_sq b t (add_pos hL hA).le]

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.tap_band
#print axioms Kasumi.FreeBoundary.Medium.Annulus.tap_det_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.ordered_taps
