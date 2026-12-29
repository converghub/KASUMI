import ImpactRailSystem
import ImpactCylinderGeometry
import ImpactOffset

/-! An exact circular liquid-gas interface underneath the sliding layers.
The smooth continuation is used to define the mesh and loads globally.
Only the central strip is used for the law of motion. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

structure Arc where
  R : ℝ
  σ : ℝ
  radius : 0 < R
  tension : 0 < σ

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

def sheet := Cylinder.sheet c.R c.radius
def graph := Surface.graph (sheet c)
def energy := Surface.isotropic (sheet c) c.σ
def gap := c.σ / c.R
def domain := Rail.domain r.d ∩ {w : X | |w 3| < c.R/2}

theorem gap_pos : 0 < gap c := div_pos c.tension c.radius

theorem open_domain : IsOpen (domain r c) :=
  (Rail.open_domain r.d).inter (isOpen_lt (continuous_apply _).abs continuous_const)

theorem level_eq : level (graph c) x = x 2 - Cylinder.height c.R (x 3) := rfl

theorem face_y : face (graph c) y 2 = Cylinder.height c.R (y 2) :=
  ins_self (2 : Slot) _ y

theorem face_z : face (graph c) y 3 = y 2 := ins_other (2 : Slot) _ y 2

theorem face_negative : face (graph c) y 2 < 0 := by
  rw [face_y]
  exact (Cylinder.height_lt c.R c.radius _).trans (neg_lt_zero.mpr one_pos)

theorem projection : project 2 (face (graph c) y) = y := project_ins _ _ _

def liquid := Offset.region (gap c) f r.p (sideState r j) r.D
def lower := Patch.split (graph c) (.leaf (liquid r f c j)) (.leaf (air r j f))
def stack := Patch.split (plane 0) (lower r f c j) (top r j)
def mesh := Patch.split (shock r.D) (stack r f c false) (stack r f c true)

def cap := Flow.physical (Surface.jacobian (sheet c) y) 0 0 0
  (Interface.capillary (Surface.unitNormal (sheet c) y) c.σ (Surface.curvature (sheet c) y)) 0

def wave := if level (graph c) x ≤ 0 then Offset.waveRate (gap c) f r.p r.D x
  else Rail.wave r f x

def loads : Flow.Loads Bool := fun e n =>
  if e.g.n = 1 then wave r f c (point e)
  else if point e 2 < 0 then cap c (project 2 (point e))
  else Rail.loads r f e n

def arcFace := meet (graph c) (.leaf (liquid r f c j)) (.leaf (air r j f))
def freeFace := meet (plane 0) (lower r f c j) (top r j)
def longitudinalFace := meet (shock r.D) (stack r f c false) (stack r f c true)

theorem arc_load : loads r f c (arcFace r f c j y) i = cap c y := by
  have hn : (arcFace r f c j y).g.n ≠ 1 := show (2 : Slot) ≠ 1 by decide
  have hy : point (arcFace r f c j y) 2 < 0 := face_negative c y
  rw [loads,if_neg hn,if_pos hy]
  exact congrArg (cap c) (projection c y)

theorem force : (loads r f c (arcFace r f c j y) i).force = Surface.force (energy c) y := by
  rw [arc_load,energy,Surface.force_isotropic]
  rfl

theorem power : (loads r f c (arcFace r f c j y) i).power = Surface.power (energy c) y := by
  rw [arc_load,cap,Flow.physical,mul_zero]
  exact (Cylinder.power_zero c.R c.radius y c.σ).symm

theorem normal_load (hy : |y 2| < c.R/2) :
    (loads r f c (arcFace r f c j y) i).force 1 = gap c := by
  rw [force,energy,sheet,Cylinder.force_eq _ _ _ _ hy,Pi.smul_apply,smul_eq_mul]
  change gap c * Surface.conormal (sheet c) y (sheet c).k = _
  rw [Surface.conormal,ins_self,mul_one]

theorem slip_load : loads r f c (slipFace r j y) i = Rail.slipRate r j := by
  have hn : (slipFace r j y).g.n ≠ 1 := show (2 : Slot) ≠ 1 by decide
  have hy : point (slipFace r j y) 2 = 1 := Rail.plane_height _ _
  rw [loads,if_neg hn,if_neg (by rw [hy]; exact not_lt.mpr zero_le_one)]
  exact Rail.slip_load _ _ _ _ _

theorem free_load : loads r f c (freeFace r f c j y) i = Flow.silent := by
  have hn : (freeFace r f c j y).g.n ≠ 1 := show (2 : Slot) ≠ 1 by decide
  have hy : point (freeFace r f c j y) 2 = 0 := Rail.plane_height _ _
  rw [loads,if_neg hn,if_neg (by rw [hy]; exact lt_irrefl _),Rail.loads,if_neg hn,if_pos hy]

theorem front_load :
    loads r f c (longitudinalFace r f c y) i = wave r f c (face (shock r.D) y) := by
  rw [loads,if_pos (show (longitudinalFace r f c y).g.n = 1 from rfl)]
  rfl

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.gap_pos
#print axioms Kasumi.Impact.Atlas.Rim.open_domain
#print axioms Kasumi.Impact.Atlas.Rim.level_eq
#print axioms Kasumi.Impact.Atlas.Rim.face_y
#print axioms Kasumi.Impact.Atlas.Rim.face_z
#print axioms Kasumi.Impact.Atlas.Rim.face_negative
#print axioms Kasumi.Impact.Atlas.Rim.projection
#print axioms Kasumi.Impact.Atlas.Rim.arc_load
#print axioms Kasumi.Impact.Atlas.Rim.force
#print axioms Kasumi.Impact.Atlas.Rim.power
#print axioms Kasumi.Impact.Atlas.Rim.normal_load
#print axioms Kasumi.Impact.Atlas.Rim.slip_load
#print axioms Kasumi.Impact.Atlas.Rim.free_load
#print axioms Kasumi.Impact.Atlas.Rim.front_load
