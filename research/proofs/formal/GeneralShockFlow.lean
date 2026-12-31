import GeneralShockBulk
import GeneralShockJump
import GeneralGraph
import GeneralHeat

/-! A moving plane with transverse shear, realized in the distributional
geometry of the full system. There are no sources on the open half-spaces. -/
noncomputable section
namespace Kasumi.General.Shock
open Coupled MeasureTheory Filter
open Impact.Atlas hiding Test

variable (f : Profile) (s : ℝ)

def plane : Graph where
  n := 1
  height y := s * y 0
  smooth := contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Axis))

theorem level_eq (x : X) : level (plane s) x = x 1 - s * x 0 := rfl

theorem slope_eq (k : Slot) (y : Vec) :
    MovingGraph.slope (plane s) k y = basis k 1 - s * basis k 0 := by
  let x := face (plane s) y
  have d := along ((level_smooth (plane s)).differentiable le_rfl x) k
  have a (j : Slot) : HasDerivAt (fun t => ray k x t j) (basis k j) 0 := by
    simpa [ray] using ((hasDerivAt_id' (0 : ℝ)).mul_const (basis k j)).const_add (x j)
  simp only [level_eq] at d
  exact d.unique ((a 1).sub ((a 0).const_mul s))

theorem weight (y : Vec) : MovingGraph.jac (plane s) y = 1 := by
  simp +decide [MovingGraph.jac, slope_eq, basis, Pi.single_apply, Fin.sum_univ_three]

theorem plane_normal (y : Vec) :
    (MovingGraph.geometry (plane s)).normal y = normal := by
  funext i
  fin_cases i <;> simp +decide [MovingGraph.geometry, weight, slope_eq, basis,
    Pi.single_apply, normal]

theorem plane_speed (y : Vec) : (MovingGraph.geometry (plane s)).speed y = s := by
  simp +decide [MovingGraph.geometry, weight, slope_eq, basis, Pi.single_apply]

theorem plane_surface : (MovingGraph.geometry (plane s)).surface = volume := by
  have e : MovingGraph.density (plane s) = fun _ => 1 := by
    funext y
    simp [MovingGraph.density, weight]
  simp [MovingGraph.geometry, e]

variable (q : Strength)

def densityScale (c : Bool) : ℝ := if c then q.R else 1
def velocityScale (c : Bool) : ℝ := if c then q.Q / q.R else q.Q
def energyScale (c : Bool) : ℝ := if c then q.down else q.up

def flow : Flow Bool Vec Unit where
  geo := MovingGraph.geometry (plane s)
  field c _ := field f s (densityScale q c) (velocityScale q c) (energyScale q c)
  phase _ _ := .gas
  transfer _ _ _ _ := 0
  input _ _ _ := 0
  entropy c _ := entropy f (densityScale q c) (energyScale q c)
  mode _ _ := .wave caloric

theorem current_regular : RegularCurrents (flow f s q) where
  mass _ c k := mass_c1 f s (densityScale q c) (velocityScale q c) (energyScale q c) k
  momentum _ i c k :=
    momentum_c1 f s (densityScale q c) (velocityScale q c) (energyScale q c) i k
  energy _ c k := total_c1 f s (densityScale q c) (velocityScale q c) (energyScale q c) k
  thermal _ c k := thermal_c1 f s (densityScale q c) (velocityScale q c) (energyScale q c) k
  piola _ a c _ := by
    simp only [Flow.current, flow, column_zero]
    exact contDiff_const
  evolution _ i a c _ := by
    simp only [Flow.current, flow, evolution_zero]
    exact contDiff_const

theorem point_eq (c : Bool) (x : X) (i : Unit) : (flow f s q).atPoint c x i =
    point f s (densityScale q c) (velocityScale q c) (energyScale q c) x := by
  simp [Flow.atPoint, flow, point]
  funext j
  simp [actionAt]

theorem interior (c : Bool) (x : X) : Interior (flow f s q) c x where
  laws i := by
    rw [point_eq]
    exact laws f s _ _ _ x (by cases c; exact one_pos; exact q.R_pos)
  viscosity i := by rw [point_eq, viscous]
  reaction := by simp [flow, Paired]
  dissipate := by simp [flow, workAt]
  energy := by simp [flow]

theorem face_eq (y : Vec) (i : Unit) :
    (flow f s q).face y i = pair f s (face (plane s) y) q := by
  simp only [Flow.face, flow, plane_normal, plane_speed]
  rfl

theorem solution : Solution (flow f s q) where
  geometry := MovingGraph.variation (plane s) (by change (1 : Slot) ≠ 0; decide)
  cover := MovingGraph.cover (plane s)
  regular := current_regular f s q
  interior c := Eventually.of_forall (interior f s q c)
  transmission := Eventually.of_forall fun y i => by
    rw [face_eq]
    exact transmission f s _ q

theorem shock (y : Vec) : (flow f s q).shock y = q.loss * f.a (face (plane s) y) := by
  simp [Flow.shock, face_eq, heating]

theorem press (y : Vec) : (flow f s q).press y = q.work * f.a (face (plane s) y) := by
  simp [Flow.press, face_eq, isentropic]

theorem positive (y : Vec) : 0 < (flow f s q).shock y := by
  rw [shock]
  exact mul_pos q.loss_pos (f.pos _)

end Kasumi.General.Shock
#print axioms Kasumi.General.Shock.level_eq
#print axioms Kasumi.General.Shock.slope_eq
#print axioms Kasumi.General.Shock.weight
#print axioms Kasumi.General.Shock.plane_normal
#print axioms Kasumi.General.Shock.plane_speed
#print axioms Kasumi.General.Shock.plane_surface
#print axioms Kasumi.General.Shock.current_regular
#print axioms Kasumi.General.Shock.point_eq
#print axioms Kasumi.General.Shock.interior
#print axioms Kasumi.General.Shock.face_eq
#print axioms Kasumi.General.Shock.solution
#print axioms Kasumi.General.Shock.shock
#print axioms Kasumi.General.Shock.press
#print axioms Kasumi.General.Shock.positive
