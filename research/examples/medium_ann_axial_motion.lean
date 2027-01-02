import medium_ann_material_integral

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

open Filter
open scoped Topology

variable {b t L A ρs G y : ℝ}

def axialSpeed (t A ρs γ : ℝ) := γ/(ρs*A)*(t-1)

def axialShift (b t L A ρs G γ y : ℝ) :=
  γ/(2*ρs*A)*(t-1)^2 + γ/(2*G*A)*
    ((y-L)-(b^2/2+L)*Real.log ((b^2+2*y)/(b^2+2*L)))

def axialShear (b t L A ρs G γ y : ℝ) :=
  G*(b^2+2*y)*deriv (axialShift b t L A ρs G γ) y / radius b t y

def axialStorage (b t L A ρs G γ y : ℝ) :=
  G/2*(b^2+2*y)*(deriv (axialShift b t L A ρs G γ) y)^2

theorem axial_time (b t L A ρs G γ y : ℝ) :
    HasDerivAt (fun u => axialShift b u L A ρs G γ y) (axialSpeed t A ρs γ) t := by
  refine (((((hasDerivAt_id' t).sub_const 1).pow 2).const_mul
    (γ/(2*ρs*A))).add_const _).congr_deriv ?_
  norm_num [axialSpeed]
  ring

theorem axial_accel (t A ρs γ : ℝ) :
    HasDerivAt (fun u => axialSpeed u A ρs γ) (γ/(ρs*A)) t := by
  exact (((hasDerivAt_id' t).sub_const 1).const_mul (γ/(ρs*A))).congr_deriv (by ring)

theorem axial_gradient (hb : 0 < b) (hL : 0 < L) (hA : 0 < A) (hG : 0 < G)
    (hy : 0 ≤ y) (t ρs γ : ℝ) :
    HasDerivAt (axialShift b t L A ρs G γ) (γ/(G*A)*(y-L)/(b^2+2*y)) y := by
  have hf := (((hasDerivAt_id' y).const_mul 2).const_add (b^2)).div_const (b^2+2*L)
  have h := (hf.log (by positivity)).const_mul (b^2/2+L)
  refine (((((hasDerivAt_id' y).sub_const L).sub h).const_mul
    (γ/(2*G*A))).const_add _).congr_deriv ?_
  have ho : 0 < b^2+2*y := by positivity
  have hu : 0 < b^2+2*L := by positivity
  field_simp
  ring

theorem axial_stationary (hb : 0 < b) (hL : 0 < L) (hA : 0 < A) (hG : 0 < G)
    (hy : 0 ≤ y) (t ρs γ : ℝ) :
    HasDerivAt (fun u => axialStorage b u L A ρs G γ y) 0 t := by
  have he : (fun u => axialStorage b u L A ρs G γ y) =
      fun _ : ℝ => G/2*(b^2+2*y)*(γ/(G*A)*(y-L)/(b^2+2*y))^2 := by
    funext u
    rw [axialStorage,(axial_gradient hb hL hA hG hy u ρs γ).deriv]
  rw [he]
  exact hasDerivAt_const _ _

theorem axial_traction (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hG : 0 < G)
    (hA : 0 < A) (hy : 0 ≤ y) (ρs γ : ℝ) :
    radius b t y * axialShear b t L A ρs G γ y = γ/A*(y-L) := by
  rw [axialShear,(axial_gradient hb hL hA hG hy t ρs γ).deriv]
  have hr := radius_pos hb ht hy
  have ho : 0 < b^2+2*y := by positivity
  field_simp
  ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.axial_time
#print axioms Kasumi.FreeBoundary.Medium.Annulus.axial_accel
#print axioms Kasumi.FreeBoundary.Medium.Annulus.axial_gradient
#print axioms Kasumi.FreeBoundary.Medium.Annulus.axial_stationary
#print axioms Kasumi.FreeBoundary.Medium.Annulus.axial_traction
