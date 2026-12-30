import ImpactCylinderRimSlices

/-! Exact separation of the three volume densities on the measured fields.
Only the transverse spatial moment changes with the wall shape. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def driftZone (y : ℝ) := if y ≤ 0 then (0:ℝ) else 1

def lossZone (j : Bool) (y : ℝ) :=
  if y ≤ 0 then 0 else if y ≤ 1 then (if j then 0 else y^2) else if j then y^2 else 0

def driftWeight (r : Rig) (t : ℝ) := 2 * Rail.drift r.d t ^ 2
def layerWeight (r : Rig) (j : Bool) (t : ℝ) :=
  2 * (r.d.ν - Rail.modulus r.d j * t) * r.d.α^2

theorem vertical_loss (l : Bool) (x : X) :
    Coupled.loss (select (Rail.stack r f j) x) l x =
      Rail.density r j * layerWeight r l (x 0) * lossZone l (x 2) := by
  simp only [Rail.stack,Rail.top,select,Rail.plane_level,sub_nonpos,lossZone]
  by_cases hy : x 2 ≤ 0
  · rw [if_pos hy,if_pos hy,mul_zero]
    exact (Rail.air_rates r f j x).2.1 l
  rw [if_neg hy,if_neg hy]
  by_cases hx : x 2 ≤ 1
  · rw [if_pos hx,if_pos hx,Rail.layer_loss]
    cases l <;> simp [Rail.visc,Rail.rate,layerWeight]
    ring
  rw [if_neg hx,if_neg hx,Rail.layer_loss]
  cases l <;> simp [Rail.visc,Rail.rate,layerWeight]
  ring

variable {r} {a b T : ℝ}

theorem axial_shape (hD : r.D = 0) (V : Flow.State Bool → Scalar)
    (G F : ℝ → ℝ) (hv : ∀ k x, V (select (Rail.stack r f k) x) x =
      Rail.density r k * G (x 0) * F (x 2)) (x : X) :
    bulk (Rail.mesh r f) V x = axialDensity r (x 1) * G (x 0) * F (x 2) := by
  simp only [bulk,Rail.mesh,select,Curved.shock_level,hD,zero_mul,sub_zero,axialDensity]
  split <;> exact hv _ x

theorem volume_drag (g : Lens) (hD : r.D = 0) (h : a < b) :
    Rail.heats r f (lensTest g c T a b) 1 =
      sectionScale r T a b (driftWeight r) * sectionMoment g c driftZone := by
  apply section_integral r c g h (select_nice (Rail.drag_nice r f))
  apply axial_shape f hD Coupled.drag
  intro k x
  rw [vertical_drag,driftZone,driftWeight]
  split <;> ring

theorem volume_loss (g : Lens) (hD : r.D = 0) (h : a < b) :
    Flow.component (Rail.mesh r f) (fun m => Coupled.loss m j) (lensTest g c T a b) =
      sectionScale r T a b (layerWeight r j) * sectionMoment g c (lossZone j) := by
  apply section_integral r c g h (select_nice (Rail.loss_nice r f j))
  exact axial_shape f hD (fun m => Coupled.loss m j) (layerWeight r j) (lossZone j)
    fun k => vertical_loss r f k j

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.vertical_loss
#print axioms Kasumi.Impact.Atlas.Cylinder.axial_shape
#print axioms Kasumi.Impact.Atlas.Cylinder.volume_drag
#print axioms Kasumi.Impact.Atlas.Cylinder.volume_loss
