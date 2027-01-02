import medium_ann_inverse

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

/-- Instantaneous radius, in physical coordinates, of the best
intermediate traction measurement for the two liquid differences. -/
def optimalRadius (H q u : ℝ) :=
  Real.sqrt (4 * darcyWeight H q u / viscWeight H q u)

variable {H q m u ε : ℝ}

theorem inside_optimum (hH : 0 < H) (hq : 0 < q) (hu : q < u) :
    let x := optimalRadius H q u
    q < x ∧ x < u ∧ x^2*viscWeight H q u = 4*darcyWeight H q u := by
  obtain ⟨hA,hB,h1,h2⟩ := tap_band hH hq hu
  have hp : 0 < optimalRadius H q u := by unfold optimalRadius; positivity
  have he : (optimalRadius H q u)^2*viscWeight H q u = 4*darcyWeight H q u := by
    rw [optimalRadius,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hB.ne']
  rw [← he] at h1 h2
  have hl := lt_of_mul_lt_mul_right h1 hB.le
  have hr := lt_of_mul_lt_mul_right h2 hB.le
  exact ⟨by nlinarith,by nlinarith,he⟩

theorem determinant_loss {x : ℝ} (hx : 0 < x) (hm : 0 < m)
    (he : x^2*viscWeight H q u = 4*darcyWeight H q u) :
    tapDet H q x u - tapDet H q m u =
      H*viscWeight H q u/2 * (x^2/m^2 - 1 - Real.log (x^2/m^2)) := by
  have form (v : ℝ) : tapDet H q v u =
      viscWeight H q v * darcyWeight H q u - darcyWeight H q v * viscWeight H q u := by
    unfold tapDet
    rw [← darcy_weight_add H q v u,← visc_weight_add H q v u]
    ring
  have ha : darcyWeight H q u = x^2*viscWeight H q u/4 := by linarith
  rw [form,form,ha]
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  unfold viscWeight darcyWeight
  push_cast
  field_simp
  ring

theorem strict_optimum (hH : 0 < H) (hq : 0 < q) (hm : q < m) (hu : m < u)
    (hne : m ≠ optimalRadius H q u) (hε : 0 < ε) :
    tapDet H q m u < tapDet H q (optimalRadius H q u) u ∧
    liquidCap H q (optimalRadius H q u) u ε < liquidCap H q m u ε := by
  obtain ⟨h1, h2, he⟩ := inside_optimum hH hq (hm.trans hu)
  have hx := hq.trans h1
  have hm' := hq.trans hm
  obtain ⟨hA,hB,_⟩ := tap_band hH hq (hm.trans hu)
  have hn : (optimalRadius H q u)^2/m^2 ≠ 1 := by
    rw [Ne,div_eq_iff (by positivity),one_mul]
    intro hh
    apply hne
    nlinarith
  have hh := Real.log_lt_sub_one_of_pos (by positivity) hn
  have hd : tapDet H q m u < tapDet H q (optimalRadius H q u) u := by
    rw [← sub_pos,determinant_loss hx hm' he]
    exact mul_pos (by positivity) (sub_pos.mpr hh)
  exact ⟨hd,div_lt_div_of_pos_left (by positivity) (tap_det_pos hH hq hm hu) hd⟩

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.inside_optimum
#print axioms Kasumi.FreeBoundary.Medium.Annulus.determinant_loss
#print axioms Kasumi.FreeBoundary.Medium.Annulus.strict_optimum
