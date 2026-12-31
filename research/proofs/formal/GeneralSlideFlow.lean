import GeneralSlideBulk
import GeneralSlideJump
import GeneralShockFlow
import GeneralConservative

/-! The drag network uses each ordered pair's velocity difference.
Mechanical energy transfers cancel, while the thermal gain is positive. -/
noncomputable section
namespace Kasumi.General.Slide
open Coupled Filter
open Impact.Atlas hiding Test

variable (s : ℝ)
def flow : Flow Bool Vec Bool where
  geo := MovingGraph.geometry (Shock.plane s)
  field := field s
  phase c _ := if c then .liquid else .gas
  transfer c x i l := (field s c l).v x - (field s c i).v x
  input c x i := supply s c i x
  entropy := entropy s
  mode _ _ := mode s

theorem current_regular : RegularCurrents (flow s) where
  mass i c k := mass_c1 s c i k
  momentum i j c k := momentum_c1 s c i j k
  energy i c k := total_c1 s c i k
  thermal i c k := thermal_c1 s c i k
  piola _ a c _ := by
    simp only [Flow.current, flow, column_zero]
    exact contDiff_const
  evolution _ j a c _ := by
    simp only [Flow.current, flow, evolution_zero]
    exact contDiff_const

theorem point_eq (c : Bool) (x : X) (i : Bool) :
    (flow s).atPoint c x i = point s c i x := by
  simp only [Flow.atPoint, flow, point]
  congr 1
  funext j
  cases i <;> fin_cases j <;>
    simp +decide [actionAt, Fintype.sum_bool, field, speed, sign, force]
  ring

theorem friction_power (c : Bool) (x : X) (i l : Bool) :
    workAt ((flow s).transfer c x) (fun j => ((flow s).atPoint c x j).velocity) i l =
      if i = l then 0 else 4 * (drift x)^2 := by
  change workAt ((flow s).transfer c x) (fun j => (field s c j).v x) i l = _
  cases i <;> cases l <;>
    simp +decide [workAt, flow, field, speed, sign,
      Fin.sum_univ_three] <;> ring

theorem interior (c : Bool) (x : X) : Interior (flow s) c x where
  laws i := by rw [point_eq]; exact laws s c i x
  viscosity i := by rw [point_eq, point_viscous]; exact zero_le_one
  reaction := by simp [flow, Paired]
  dissipate i l := by
    rw [friction_power]
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
  energy := by simp [flow, supply, Fintype.sum_bool, sign]

theorem face_eq (y : Vec) (i : Bool) :
    (flow s).face y i = pair s i (face (Shock.plane s) y) := by
  simp only [Flow.face, flow, Shock.plane_normal, Shock.plane_speed]
  rfl

theorem solution : Solution (flow s) where
  geometry := MovingGraph.variation (Shock.plane s) (by change (1 : Slot) ≠ 0; decide)
  cover := MovingGraph.cover (Shock.plane s)
  regular := current_regular s
  interior c := Eventually.of_forall (interior s c)
  transmission := Eventually.of_forall fun y i => by
    rw [face_eq]
    exact transmission s i _

theorem compatible : Compatible (flow s) where
  columns _ _ := Eventually.of_forall fun _ => by
    simp [Geometry.jump, Flow.current, flow, column_zero]
  matrix _ _ _ := Eventually.of_forall fun _ => by
    simp [Geometry.jump, Flow.current, flow, evolution_zero]

theorem slip (y : Vec) : (flow s).slip y = 2 := by
  norm_num [Flow.slip, face_eq, friction, Fintype.sum_bool]

theorem shock (y : Vec) : (flow s).shock y = 0 := by
  simp [Flow.shock, face_eq, pair, Face.Pair.shock, mode]

theorem press (y : Vec) : (flow s).press y = 0 := by
  simp [Flow.press, face_eq, pair, Face.Pair.compression, mode]

theorem compression (c : Bool) (x : X) : (flow s).compression c x = 0 := by
  simp [Flow.compression, point_eq, point_compression]

theorem visc (b c : Bool) (x : X) : (flow s).visc b c x = if b then 0 else 2 := by
  simp only [Flow.visc, loss, point_eq, point_viscous]
  cases b <;> cases c <;> simp +decide [flow, Flow.solid, Fintype.sum_bool]

theorem drag (c : Bool) (x : X) : (flow s).drag c x = 4 * (drift x)^2 := by
  simp [Flow.drag, dragAt, friction_power, Fintype.sum_bool]

theorem drag_pos (c : Bool) (x : X) : 0 < (flow s).drag c x := by
  rw [drag]
  exact mul_pos (by norm_num) (pow_pos (Real.exp_pos _) _)

end Kasumi.General.Slide
#print axioms Kasumi.General.Slide.current_regular
#print axioms Kasumi.General.Slide.point_eq
#print axioms Kasumi.General.Slide.friction_power
#print axioms Kasumi.General.Slide.interior
#print axioms Kasumi.General.Slide.face_eq
#print axioms Kasumi.General.Slide.solution
#print axioms Kasumi.General.Slide.compatible
#print axioms Kasumi.General.Slide.slip
#print axioms Kasumi.General.Slide.shock
#print axioms Kasumi.General.Slide.press
#print axioms Kasumi.General.Slide.compression
#print axioms Kasumi.General.Slide.visc
#print axioms Kasumi.General.Slide.drag
#print axioms Kasumi.General.Slide.drag_pos
