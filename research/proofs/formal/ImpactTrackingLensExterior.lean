import ImpactTrackingLensSideIntegral
import ImpactTrackingLensVertical
import ImpactTrackingLensEndpoint

/-! Direct integration of the six exterior traces. The lateral convection cancels in pairs. Neither the material heat rate nor the pressure work enters this evaluation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Reinforced (Material experiment)
open Film (sign)
variable {r : Rig} {f : Profile} {c : Arc} {S : Material} {L T : ℝ}
variable (hp : Every (Reinforced.Fits S) (Rim.mesh r f c))


theorem side_stack (r : Rig) (f : Profile) (c : Arc) (j : Bool) (g : Graph) (s : ℝ)
    (h : g.n = 3) (y : Vec) :
    current (near g s (Rim.stack r f c j) y) 3 (face g y) =
      2*layerEnergy r j * sideField r (face g y 0,face g y 2) := by
  have hn : g.n ≠ 2 := by rw [h]; decide
  rw [Rim.stack,near,stack_look _ _ _ hn,sub_zero]
  by_cases hl : face g y 2 ≤ 0
  · rw [if_pos hl,Rim.lower,near,side_lower _ _ hl,mul_zero]
    split
    · exact (offset_beam _ _ _ _ _).2.2.2
    exact (beam _ _ _ _).2.2.2
  simp only [if_neg hl,Rail.top,near,stack_look _ _ _ hn,sub_nonpos,
    side_upper r (face g y 0,face g y 2) (lt_of_not_ge hl)]
  split
  · exact (hot_beam r j false _).2.2.2
  exact (hot_beam r j true _).2.2.2

theorem side_trace (r : Rig) (f : Profile) (c : Arc) (L : ℝ) (j : Bool) (y : Vec) :
    inwardCurrent current (Rim.mesh (rest r) f c) 3 (cuts c L 2 j) y =
      2*layerEnergy r (downstream (y 1)) * sideField r (y 0,y 2) := by
  let w := (cuts c L 2 j).wall
  have hg : w.g = Control.plane 3 (if j then c.R/2 else -(c.R/2)) := by cases j <;> rfl
  have hn : w.g.n ≠ 1 := by rw [hg]; exact (by decide : (3:Slot) ≠ 1)
  have he : w.g.n = 3 := by rw [hg]; rfl
  change current (near w.g w.s _ y) 3 (face w.g y) = _
  rw [transverse_choice _ _ _ _ _ hn,side_stack _ _ _ _ _ _ he,hg,plane_z]
  rfl

def sideFlow (r : Rig) (L T : ℝ) :=
  2*L*(layerEnergy r false + layerEnergy r true)*sideFactor r T

def exteriorFlow (r : Rig) (f : Profile) (c : Arc) (L T : ℝ) :=
  axialFlow r f c T true - axialFlow r f c T false + topFlow r c L T

include hp

theorem side_panel (hL : 0 < L) (hT : 0 < T) (j : Bool) :
    panel r f c S L T 2 j = sign j * sideFlow r L T := by
  have he : viewport (cuts c L 2 j) T = column T L (Ioo (-2-c.R) 2) :=
    Set.ext (z_visible c j L T)
  rw [flux_form hp,he,show (2:Axis).succ = 3 from rfl,
    column_integral hL T _ measurableSet_Ioo (fun b => 2*layerEnergy r b)
      (sideField r) (fun y _ => side_trace r f c L j y),side_integral _ _ hT,sideFlow]
  ring

theorem exterior_value (hL : 0 < L) (hT : 0 < T) (q : ℝ) :
    (Rail.Window.report r f c S (Rail.AppMaterial.tracking r c L) 0 T q).exterior =
      exteriorFlow r f c L T := by
  rw [six_panels]
  rw [x_panel hp hL hT,x_panel hp hL hT,bottom_panel hp,top_panel hp hL hT,
    side_panel hp hL hT,side_panel hp hL hT,exteriorFlow,
    show sign true = 1 from rfl,show sign false = -1 from rfl]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.side_stack
#print axioms Kasumi.Impact.Atlas.TrackingLens.side_trace
#print axioms Kasumi.Impact.Atlas.TrackingLens.side_panel
#print axioms Kasumi.Impact.Atlas.TrackingLens.exterior_value
