import medium_ann_material_motion
import medium_ann_material_stress

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

variable {b t y : ℝ}

theorem stretch_domain (b t : ℝ) (hy : 0 ≤ y) :
    (radius b t y)^2 - offset b t = b^2+2*y := by
  rw [radius_sq b t hy,offset]
  ring

theorem elastic_power (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) (G : ℝ) :
    HasDerivAt (fun u => stored b u G y)
      (stretch b t G (radius b t y) * (rate b t/(radius b t y)^2)) t := by
  have hr := radius_pos hb ht hy
  have hd := ((radius_time hb ht hy).pow 2).div_const (b^2+2*y)
  have hz : 0 < b^2+2*y := by positivity
  have hp : 0 < strain b t y := div_pos (sq_pos_of_pos hr) hz
  have hi := (hasDerivAt_const t (1:ℝ)).div hd hp.ne'
  refine (((hd.add hi).sub_const 2).const_mul (G/2)).congr_deriv ?_
  rw [stretch,stretch_domain b t hy]
  norm_num
  field_simp
  ring

theorem radial_kinetic (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) (ρ : ℝ) :
    HasDerivAt (fun u => ρ/2*(radial b u (radius b u y))^2)
      (ρ*accel b t (radius b t y)*radial b t (radius b t y)) t := by
  refine (((radius_accel hb ht hy).pow 2).const_mul (ρ/2)).congr_deriv ?_
  norm_num [accel,radial]
  ring

theorem liquid_flux (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) (P ρl α μ : ℝ) :
    let r := radius b t y
    HasDerivAt (fun u => rate b t * liquidT b t P ρl α μ (radius b t u))
      (ρl*accel b t r*radial b t r + drag b t α r + visc b t μ r) y := by
  have hr := radius_pos hb ht hy
  have hd := liquid_momentum b t P ρl α μ hr
  refine ((hd.comp y (radius_label hb ht hy)).const_mul (rate b t)).congr_deriv ?_
  unfold drag visc liquidGap radial
  field_simp
  ring

theorem solid_flux (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y) (P L ρl ρs α μ G η : ℝ) :
    let r := radius b t y
    HasDerivAt (fun u => rate b t * solidT b t P L ρl ρs α μ G η (radius b t u))
      (ρs*accel b t r*radial b t r + stretch b t G r*(rate b t/r^2) + visc b t η r) y := by
  have hr := radius_pos hb ht hy
  have hz : 0 < (radius b t y)^2 - offset b t := by rw [stretch_domain b t hy]; positivity
  have hd := solid_momentum P L ρl ρs α μ G η hr hz
  refine ((hd.comp y (radius_label hb ht hy)).const_mul (rate b t)).congr_deriv ?_
  unfold visc solidGap liquidGap radial
  field_simp
  ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.stretch_domain
#print axioms Kasumi.FreeBoundary.Medium.Annulus.elastic_power
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radial_kinetic
#print axioms Kasumi.FreeBoundary.Medium.Annulus.liquid_flux
#print axioms Kasumi.FreeBoundary.Medium.Annulus.solid_flux
