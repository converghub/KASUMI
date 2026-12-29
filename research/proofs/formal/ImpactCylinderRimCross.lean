import ImpactCylinderRimSystem

/-! The intersection travels with both graphs. The power below is the power
in the actual load entering both sets of flux balances. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def boundary (y : Vec) : Flow.Face Bool :=
  meet (graph (moving c.R c.radius v))
    (.leaf (Boost.state v (Rim.liquid r f c j))) (.leaf (Boost.state v (Rail.air r j f))) y

def cross (t z : ℝ) := Boost.pull (-v) (Rim.crossing r c t z)
def seam (t z : ℝ) := Boost.pull (-v) (Rail.junction r t z)
def surfacePoint (t z : ℝ) := Boost.chart (-v) 2 ![t,r.D*t,z]

theorem boundary_frame (y : Vec) :
    boundary r f c v j y = Boost.edge v (Rim.arcFace r f c j (Boost.chart v 2 y)) := by
  rw [boundary,moving_graph]
  exact Boost.meet_mesh v (g := Rim.graph c) (l := .leaf (Rim.liquid r f c j))
    (r := .leaf (Rail.air r j f)) (show (2 : Slot) ≠ 0 by decide) trivial trivial y

theorem boundary_load (y : Vec) :
    let u := traction r f c v (boundary r f c v j y) i
    let E := isotropic (moving c.R c.radius v) c.σ
    u.force = force E y ∧ u.power = Surface.power E y ∧
      u.work = 0 ∧ u.shock = 0 ∧ u.slip = 0 := by
  dsimp only [traction]
  rw [boundary_frame,Boost.loads_edge]
  simp only [Boost.rates,Rim.force,Rim.power,moving_force,moving_power]
  rw [Rim.arc_load,Rim.cap,Flow.physical]
  simp only [Rim.energy,Rim.sheet,power_zero,zero_add,mul_zero,and_self]

theorem cross_formula (t z : ℝ) :
    cross r c v t z =
      ![t,(r.D + v 0)*t,height c.R z + v 1*t,z + v 2*t] := by
  funext a
  cases a using Fin.cases with
  | zero => exact Boost.pull_time _ _
  | succ a =>
    rw [cross,Boost.pull_space]
    fin_cases a <;> simp [Rim.crossing]
    ring

theorem cross_location (t z : ℝ) :
    level (graph (moving c.R c.radius v)) (cross r c v t z) = 0 ∧
      level (Boost.graph v (shock r.D)) (cross r c v t z) = 0 := by
  rw [moving_graph,Boost.level_graph v (g := graph (sheet c.R c.radius)) (show (2 : Slot) ≠ 0 by decide),
    Boost.level_graph v (g := shock r.D) (show (1 : Slot) ≠ 0 by decide)]
  simp only [cross,Function.comp_apply,Boost.pull_neg]
  exact Rim.common r c t z

theorem face_cross (t z : ℝ) :
    face (graph (moving c.R c.radius v)) (surfacePoint r v t z) = cross r c v t z := by
  apply (Function.LeftInverse.injective (Boost.pull_cancel v))
  rw [moving_face,surfacePoint,Boost.chart_neg,cross,Boost.pull_neg]
  funext a
  fin_cases a <;> rfl

theorem cross_power (t z : ℝ) (hz : |z| < c.R/2) :
    let u := traction r f c v (boundary r f c v j (surfacePoint r v t z)) i
    u.force 1 = Rim.gap c ∧
    u.power = Rim.gap c * (v 1 - z / Real.sqrt (c.R^2 - z^2) * v 2) := by
  dsimp only
  constructor
  · rw [traction,boundary_frame,surfacePoint,Boost.chart_neg,Boost.loads_edge]
    exact Rim.normal_load _ _ _ _ _ _ hz
  let y := surfacePoint r v t z
  have he : y 2 - v 2 * y 0 = z := congrFun
    (Boost.chart_neg v 2 (![t,r.D*t,z] : Vec)) 2
  have hs : |y 2 - v 2 * y 0| < c.R / 2 := by rw [he]; exact hz
  rw [(boundary_load r f c v i j y).2.1,moving_power_eq _ _ v y _ hs,he]
  rfl

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.boundary_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.boundary_load
#print axioms Kasumi.Impact.Atlas.Cylinder.cross_formula
#print axioms Kasumi.Impact.Atlas.Cylinder.cross_location
#print axioms Kasumi.Impact.Atlas.Cylinder.face_cross
#print axioms Kasumi.Impact.Atlas.Cylinder.cross_power
