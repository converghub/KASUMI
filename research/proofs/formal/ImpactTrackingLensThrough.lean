import ImpactTrackingLensVisibility

/-! One-sided ownership of the shock and both cold phases on the two axial faces. Convection is measured relative to the wall velocity. -/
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


theorem flat_look (g w : Graph) (s : ℝ) (y : Vec) (h : dx g.n (level w) (face g y) = 0) :
    look g w s y = level w (face g y) := by
  rw [look,h,mul_zero]
  split <;> first | rfl | exact Eq.symm (by assumption)

theorem stack_look (g : Graph) (s : ℝ) (y : Vec) (h : g.n ≠ 2) (u : ℝ) :
    look g (Rail.plane u) s y = face g y 2 - u := by
  rw [flat_look,Rail.plane_level]
  simp [Rail.plane,Curved.wall_dx,basis,Pi.single_apply,h,h.symm]

theorem shock_look (g : Graph) (s : ℝ) (y : Vec) (h : g.n ≠ 1) :
    look g (shock (rest r).D) s y = face g y 1 := by
  rw [flat_look,Curved.shock_level]
  · simp [rest]
  simp [Curved.shock_dx,rest,basis,Pi.single_apply,h,h.symm]

theorem curved_look (g : Graph) (s : ℝ) (y : Vec) (h : g.n = 1) :
    look g (Rim.graph c) s y = level (Rim.graph c) (face g y) := by
  apply flat_look
  let H : Curved.Sheet := ⟨height c.R,(height_smooth c.R c.radius).of_le (by norm_num)⟩
  change dx g.n (level (Curved.wall H)) (face g y) = _
  simp +decide [h,Curved.wall_dx,basis,Pi.single_apply]

theorem near_stack (u s : ℝ) (y : Vec) :
    near (Control.plane 1 u) s (Rim.stack r f c j) y =
    select (Rim.stack r f c j) (face (Control.plane 1 u) y) := by
  have hn : (Control.plane 1 u).n ≠ 2 := (by decide : (1:Slot) ≠ 2)
  simp only [Rim.stack,Rim.lower,Rail.top,near,select,stack_look _ _ _ hn,
    curved_look c (Control.plane 1 u) s y rfl,Rail.plane_level]

theorem x_state (hL : 0 < L) (y : Vec) :
    let w := (cuts c L 0 j).wall
    near w.g w.s (Rim.mesh (rest r) f c) y =
      select (Rim.stack (rest r) f c j) (face w.g y) := by
  intro w
  have hx : level (shock (rest r).D) (face w.g y) = if j then L else -L := by
    cases j <;> simp [w,cuts,lower,upper,Curved.shock_level,plane_x,rest]
  have hg : w.g = Control.plane 1 (if j then L else -L) := by cases j <;> rfl
  rw [Rim.mesh,near,look,hx,hg]
  cases j <;> simp only [Bool.false_eq_true,if_false,if_true]
  · rw [if_neg (neg_ne_zero.mpr hL.ne'),if_pos (neg_nonpos.mpr hL.le),near_stack]
  rw [if_neg hL.ne',if_neg (not_le.mpr hL),near_stack]

def fluxStack (r : Rig) (f : Profile) (c : Arc) (j : Bool) :=
  stackValue c (fun y => 2 * gasSpeed r j * airEnergy r j * f.u y)
    (fun y => 2 * gasSpeed r j * (airEnergy r j + Rim.gap c) * f.u y)
    (fun _ => 2 * layerSpeed r j * layerEnergy r j) (fun _ => 2 * layerSpeed r j * layerEnergy r j)

theorem stack_flux (x : X) :
    let m := select (Rim.stack r f c j) x
    current m 1 x - r.D * current m 0 x = fluxStack r f c j (x 3,x 2) := by
  simp only [Rim.stack,Rim.lower,Rail.top,fluxStack,stackValue,select,Rim.level_eq,
    Rail.plane_level,sub_nonpos]
  split_ifs <;> first | exact (beam r f j x).2.1 | exact (offset_beam r f c j x).2.1 |
    exact (hot_beam r j true x).2.1 | exact (hot_beam r j false x).2.1

theorem relative_layer : layerSpeed (rest r) j = layerSpeed r j := by
  cases j <;> simp [layerSpeed,Rail.speed,Rail.initial,rest]
  ring

theorem x_trace (hL : 0 < L) (y : Vec) :
    inwardCurrent current (Rim.mesh (rest r) f c) 1 (cuts c L 0 j) y =
      fluxStack r f c j (y 2,y 1) := by
  let w := (cuts c L 0 j).wall
  have hh := stack_flux (rest r) f c j (face w.g y)
  have hg : w.g = Control.plane 1 (if j then L else -L) := by cases j <;> rfl
  dsimp only at hh
  rw [show (rest r).D = 0 from rfl,zero_mul,sub_zero,fluxStack,relative_layer] at hh
  rw [inwardCurrent,x_state r f c j hL y]
  refine hh.trans ?_
  rw [hg,plane_x]
  rfl

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.flat_look
#print axioms Kasumi.Impact.Atlas.TrackingLens.stack_look
#print axioms Kasumi.Impact.Atlas.TrackingLens.shock_look
#print axioms Kasumi.Impact.Atlas.TrackingLens.curved_look
#print axioms Kasumi.Impact.Atlas.TrackingLens.near_stack
#print axioms Kasumi.Impact.Atlas.TrackingLens.x_state
#print axioms Kasumi.Impact.Atlas.TrackingLens.stack_flux
#print axioms Kasumi.Impact.Atlas.TrackingLens.relative_layer
#print axioms Kasumi.Impact.Atlas.TrackingLens.x_trace
