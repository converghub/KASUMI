import ImpactTrackingLensGeometry

/-! Each positive lens contains the shock. The unknown constitutive contribution is weighted by the exact exposure on the moving slab, independent of the width. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}

open Rail.Stability (exposure)
def patch (c : Arc) (T a b : ℝ) (y : Vec) :=
  (Ioo a b).indicator (fun _ => (1:ℝ)) (y 2) *
    ((Ioo 0 T).indicator (fun _ => (1:ℝ)) (y 0) *
      (Ioo (-2-c.R) 2).indicator (fun _ => (1:ℝ)) (y 1))

theorem on_wave (y : Vec) :
    mask r c g T a b (face (shock r.D) y) = patch c T a b y := by
  classical
  rw [mask,Control.unit,indicator_apply,patch,indicator_apply,indicator_apply,indicator_apply]
  simp only [moving_mem,Curved.shock_face,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,sub_self,abs_zero,g.positive]
  split_ifs <;> first | tauto | simp

theorem front (l : Lens) :
    Rail.heats r f (mask r c g T a b) 0 =
      Rail.heats r f (mask r c l T a b) 0 := by
  rw [Rail.shock_integral,Rail.shock_integral]
  simp only [area,on_wave]

theorem on_solid (y : Vec) :
    (if 1 < face (shock r.D) y 2 then 2 else 0) *
      mask r c g T a b (face (shock r.D) y) =
    2 * ((Ioo a b).indicator (fun _ => (1:ℝ)) (y 2) *
      ((Ioo 0 T).indicator (fun _ => (1:ℝ)) (y 0) *
        (Ioo 1 2).indicator (fun _ => (1:ℝ)) (y 1))) := by
  rw [on_wave]
  by_cases h : 1 < y 1
  · have he : -2-c.R < y 1 := by linarith [c.radius]
    simp [Curved.shock_face,patch,h,he,indicator_apply]
  simp [Curved.shock_face,h,indicator_apply]

theorem exposure_eq (hT : 0 < T) (h : a < b) :
    exposure r (mask r c g T a b) = 2*T*(b-a) := by
  rw [exposure,area]
  simp only [on_solid,integral_const_mul]
  have he := Cylinder.separate ((Ioo a b).indicator (fun _ => (1:ℝ)))
    (fun y => (Ioo 0 T).indicator (fun _ => (1:ℝ)) (y 0) *
      (Ioo 1 2).indicator (fun _ => (1:ℝ)) (y 1))
  rw [coordinates,open_length a b h,open_length 0 T hT,open_length 1 2 (by norm_num)] at he
  simp only [Cylinder.base,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  rw [he]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.on_wave
#print axioms Kasumi.Impact.Atlas.TrackingLens.front
#print axioms Kasumi.Impact.Atlas.TrackingLens.on_solid
#print axioms Kasumi.Impact.Atlas.TrackingLens.exposure_eq
