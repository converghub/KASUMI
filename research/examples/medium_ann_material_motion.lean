import medium_ann_base
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

variable {b t y : ℝ}

theorem radius_pos (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) :
    0 < radius b t y := by
  unfold radius face
  positivity

theorem radius_sq (b t : ℝ) (hy : 0 ≤ y) :
    (radius b t y)^2 = (face b t)^2+2*y := by
  exact Real.sq_sqrt (by positivity)

theorem radius_time (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) :
    HasDerivAt (fun s => radius b s y) (rate b t / radius b t y) t := by
  have hq : HasDerivAt (face b) (2*b*t) t := by
    exact (((hasDerivAt_id' t).pow 2).const_mul b).congr_deriv (by norm_num; ring)
  have hx : 0 < (face b t)^2 + 2*y := by unfold face; positivity
  refine ((((hq.pow 2).add_const (2*y)).sqrt hx.ne')).congr_deriv ?_
  simp only [radius,face,rate,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem radius_label (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) :
    HasDerivAt (radius b t) (1 / radius b t y) y := by
  have hx : 0 < (face b t)^2 + 2*y := by unfold face; positivity
  refine ((((hasDerivAt_id' y).const_mul 2).const_add ((face b t)^2)).sqrt hx.ne').congr_deriv ?_
  unfold radius
  ring

theorem radial_jacobian (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) :
    let R := radius b 1 y
    let r := radius b t y
    HasDerivAt (fun u => radius b t ((u^2-b^2)/2)) (R/r) R ∧ (R/r)*(r/R)=1 := by
  have h1 : 0 < radius b 1 y := radius_pos hb one_pos hy
  have hr := radius_pos hb ht hy
  have he : ((radius b 1 y)^2 - b^2)/2 = y := by
    rw [radius_sq b 1 hy, face]
    ring
  dsimp only
  refine ⟨?_, by field_simp⟩
  have hv : HasDerivAt (fun u => (u^2-b^2)/2) (radius b 1 y) (radius b 1 y) :=
    ((((hasDerivAt_id' (radius b 1 y)).pow 2).sub_const (b^2)).div_const 2).congr_deriv
      (by norm_num)
  have hf : HasDerivAt (radius b t) (1 / radius b t y) (((radius b 1 y)^2 - b^2)/2) := by
    rw [he]
    exact radius_label hb ht hy
  refine (hf.comp (radius b 1 y) hv).congr_deriv ?_
  ring

theorem radius_accel (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) :
    HasDerivAt (fun s => rate b s / radius b s y)
      (slope b t / radius b t y - (rate b t)^2/(radius b t y)^3) t := by
  have hH : HasDerivAt (rate b) (slope b t) t := by
    exact (((hasDerivAt_id' t).pow 3).const_mul (2*b^2)).congr_deriv (by norm_num [slope]; ring)
  have hr := radius_pos hb ht hy
  refine (hH.div (radius_time hb ht hy) hr.ne').congr_deriv ?_
  field_simp
  ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radius_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radius_sq
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radius_time
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radius_label
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radial_jacobian
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radius_accel
