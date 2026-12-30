import ImpactRailJoints

/-! One shock, two interfaces and six open regions. A single set of
loads is computed from location, state and material parameters. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

def top := Patch.split (plane 1) (.leaf (layers r false j)) (.leaf (layers r true j))
def stack := Patch.split (plane 0) (.leaf (air r j f)) (top r j)
def mesh := Patch.split (shock r.D) (stack r f false) (stack r f true)

def wave :=
  if x 2 ≤ 0 then Curved.waveRate f r.p r.D x
  else if x 2 ≤ 1 then frontRate r false else frontRate r true

def loads : Flow.Loads Bool := fun e n =>
  if e.g.n = 1 then wave r f (point e)
  else if point e 2 = 0 then Flow.silent
  else Flow.physical 1 0 0
    ((e.l.phase n).ρ (point e) * r.d.ν * r.d.α * r.d.V) 0 0

def slipFace := meet (plane 1) (.leaf (layers r false j)) (.leaf (layers r true j))
def freeFace := meet (plane 0) (.leaf (air r j f)) (top r j)
def longitudinalFace := meet (shock r.D) (stack r f false) (stack r f true)

variable (y : Vec)

theorem plane_level (a : ℝ) : level (plane a) x = x 2 - a := rfl

theorem plane_height (a : ℝ) : face (plane a) y 2 = a := ins_self (2 : Slot) _ y

theorem plane_look (D s a : ℝ) :
    look (shock D) (plane a) s y = face (shock D) y 2 - a := by
  unfold look
  rw [plane_level]
  split
  · rename_i h
    rw [h]
    simp +decide [plane,Curved.wall_dx,shock,basis,Pi.single_apply]
  rfl

theorem neighbour (s : ℝ) : near (plane 0) s (top r j) y = layers r false j := by
  have ht : level (plane 1) (face (plane 0) y) < 0 := by
    rw [plane_level,plane_height]
    norm_num
  simp only [top,near,look,if_neg ht.ne,if_pos ht.le]

theorem adjacent (D s : ℝ) :
    near (shock D) s (stack r f j) y =
      if face (shock D) y 2 ≤ 0 then air r j f
      else if face (shock D) y 2 ≤ 1 then layers r false j else layers r true j := by
  simp only [stack,top,near,plane_look,sub_nonpos]

theorem slip_load : loads r f (slipFace r j y) i = slipRate r j := by
  have hn : (slipFace r j y).g.n ≠ 1 := show (2 : Slot) ≠ 1 by decide
  have hy : point (slipFace r j y) 2 = 1 := plane_height _ _
  rw [loads,if_neg hn,if_neg (hy.symm ▸ one_ne_zero)]
  change Flow.physical 1 0 0 ((phase r false j).ρ * r.d.ν * r.d.α * r.d.V) 0 0 = _
  rw [phase_density]
  rfl

theorem free_load : loads r f (freeFace r f j y) i = Flow.silent := by
  have hn : (freeFace r f j y).g.n ≠ 1 := show (2 : Slot) ≠ 1 by decide
  have hy : point (freeFace r f j y) 2 = 0 := plane_height _ _
  rw [loads,if_neg hn,if_pos hy]

theorem front_load :
    loads r f (longitudinalFace r f y) i = wave r f (face (shock r.D) y) := by
  rw [loads,if_pos (show (longitudinalFace r f y).g.n = 1 from rfl)]
  rfl

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.plane_level
#print axioms Kasumi.Impact.Atlas.Rail.plane_height
#print axioms Kasumi.Impact.Atlas.Rail.plane_look
#print axioms Kasumi.Impact.Atlas.Rail.neighbour
#print axioms Kasumi.Impact.Atlas.Rail.adjacent
#print axioms Kasumi.Impact.Atlas.Rail.slip_load
#print axioms Kasumi.Impact.Atlas.Rail.free_load
#print axioms Kasumi.Impact.Atlas.Rail.front_load
