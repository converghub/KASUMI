import medium_ann_base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

variable {b t r : ℝ}

theorem primitive_grad (b t ρ α μ : ℝ) (hr : 0 < r) :
    HasDerivAt (primitive b t ρ α μ)
      (ρ*accel b t r + liquidGap b t μ r/r + α*radial b t r) r := by
  have h := hasDerivAt_id' r
  have hd := ((hasDerivAt_const r (1:ℝ)).div (h.pow 2) (pow_ne_zero 2 hr.ne'))
  have hp := (h.log hr.ne').const_mul (ρ*slope b t + α*rate b t)
  refine (hp.add (hd.const_mul ((ρ*(rate b t)^2-4*μ*rate b t)/2))).congr_deriv ?_
  norm_num [accel,liquidGap,radial]
  field_simp
  ring

theorem potential_grad (G : ℝ) (hr : 0 < r) (hz : 0 < r^2-offset b t) :
    HasDerivAt (potential b t G) (stretch b t G r/r) r := by
  have h := hasDerivAt_id' r
  have hd := (hasDerivAt_const r (offset b t)).div (h.pow 2) (pow_ne_zero 2 hr.ne')
  have hp := (((h.pow 2).sub_const (offset b t)).log hz.ne').sub
    ((h.log hr.ne').const_mul 2)
  refine ((hp.sub hd).const_mul (G/2)).congr_deriv ?_
  norm_num [stretch]
  field_simp
  ring

theorem liquid_momentum (b t P ρl α μ : ℝ) (hr : 0 < r) :
    HasDerivAt (liquidT b t P ρl α μ)
      (ρl*accel b t r + liquidGap b t μ r/r + α*radial b t r) r :=
  ((primitive_grad b t ρl α μ hr).sub_const _).const_add _

theorem solid_momentum (P L ρl ρs α μ G η : ℝ) (hr : 0 < r)
    (hz : 0 < r^2-offset b t) :
    HasDerivAt (solidT b t P L ρl ρs α μ G η)
      (ρs*accel b t r + solidGap b t G η r/r) r := by
  let x := radius b t L
  have h := ((primitive_grad b t ρs 0 η hr).sub_const
    (primitive b t ρs 0 η x)).const_add (liquidT b t P ρl α μ x)
  refine (h.add ((potential_grad G hr hz).sub_const (potential b t G x))).congr_deriv ?_
  unfold solidGap
  ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.primitive_grad
#print axioms Kasumi.FreeBoundary.Medium.Annulus.potential_grad
#print axioms Kasumi.FreeBoundary.Medium.Annulus.liquid_momentum
#print axioms Kasumi.FreeBoundary.Medium.Annulus.solid_momentum
