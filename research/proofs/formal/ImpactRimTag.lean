import ImpactRimSystem
import ImpactSurfaceConverse

/-! The actual phase fields determine the side of the circular interface.
The offset liquid has zero interphase resistance and a positive gap
between specific energy and temperature, in the chosen units. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

def tag (m : Flow.State Bool) : ℝ :=
  if m.resistance 0 false true = 0 ∧ (m.phase false).θ 0 < (m.phase false).e 0
  then 0 else 1

def membranes (_ : Bool) : Surface.Layer (Flow.State Bool) := ⟨sheet c,energy c,tag⟩

theorem tag_liquid : tag (liquid r f c j) = 0 := by
  apply if_pos
  refine ⟨rfl,?_⟩
  exact lt_add_of_pos_right _ (div_pos (gap_pos c) (Crossing.rho_pos f (sideState r j) 0))

theorem tag_air : tag (air r j f) = 1 := by
  apply if_neg
  exact fun h => (lt_irrefl ((air r j f).phase false |>.θ 0)) h.2

theorem tag_layers : tag (layers r i j) = 1 := by
  apply if_neg
  exact fun h => (half_pos (Rail.phase r i j).density).ne' h.1

theorem tag_stack :
    tag (select (stack r f c j) x) = if level (graph c) x ≤ 0 then 0 else 1 := by
  simp only [stack,lower,top,select,Rail.plane_level,sub_nonpos]
  by_cases h : level (graph c) x ≤ 0
  · simp only [if_pos (below c x h).le,if_pos h,tag_liquid]
  simp only [if_neg h]
  split_ifs <;> first | exact tag_air _ _ _ | exact tag_layers _ _ _

theorem tag_mesh :
    tag (select (mesh r f c) x) = if level (graph c) x ≤ 0 then 0 else 1 := by
  rw [mesh,select]
  split <;> exact tag_stack _ _ _ _ _

theorem presents (A : Set X) : Surface.presents (mesh r f c) (membranes c) A :=
  fun _ => Eventually.of_forall fun z _ => tag_mesh r f c z

theorem stamp_arc :
    Surface.stamp (graph c) tag (arcFace r f c j y) = 1 := by
  change (tag (air r j f) - tag (liquid r f c j)) *
    dx (graph c).n (level (graph c)) (face (graph c) y) = 1
  rw [tag_air,tag_liquid,sub_zero,transverse,one_mul]

theorem stamp_slip :
    Surface.stamp (graph c) tag (slipFace r j y) = 0 := by
  change (tag (layers r true j) - tag (layers r false j)) * _ = 0
  rw [tag_layers,tag_layers,sub_self,zero_mul]

theorem stamp_free :
    Surface.stamp (graph c) tag (freeFace r f c j y) = 0 := by
  change (tag (near (plane 0) 1 (top r j) y) -
    tag (near (plane 0) (-1) (lower r f c j) y)) * _ = 0
  rw [neighbour,Rail.neighbour,tag_air,tag_layers,sub_self,zero_mul]

theorem stamp_front :
    Surface.stamp (graph c) tag (longitudinalFace r f c y) = 0 := by
  have hz : dx (graph c).n (level (shock r.D)) (face (shock r.D) y) = 0 := by
    change dx 2 (level (shock r.D)) _ = _
    simp +decide [Curved.shock_dx,basis,Pi.single_apply]
  change (_ - _) * dx (graph c).n (level (shock r.D)) (face (shock r.D) y) = 0
  rw [hz,mul_zero]

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.tag_liquid
#print axioms Kasumi.Impact.Atlas.Rim.tag_air
#print axioms Kasumi.Impact.Atlas.Rim.tag_layers
#print axioms Kasumi.Impact.Atlas.Rim.tag_stack
#print axioms Kasumi.Impact.Atlas.Rim.tag_mesh
#print axioms Kasumi.Impact.Atlas.Rim.presents
#print axioms Kasumi.Impact.Atlas.Rim.stamp_arc
#print axioms Kasumi.Impact.Atlas.Rim.stamp_slip
#print axioms Kasumi.Impact.Atlas.Rim.stamp_free
#print axioms Kasumi.Impact.Atlas.Rim.stamp_front
