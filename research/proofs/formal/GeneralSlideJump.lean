import GeneralSlideField
import GeneralShockJump
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! No normal mass flux, positive tangential slip, no net surface
work and an exact balance of total energy across the material cut. -/
noncomputable section
namespace Kasumi.General.Slide
open Coupled

def wall (s : ℝ) : Vec := fun j => if j = 0 then s else 0
def mode (s : ℝ) : Face.Mode := .material 1 (-1) 0 (wall s)

variable (s : ℝ) (c i : Bool) (x : X)
def entropy := Real.log ((field s c i).e x)
def state := traceAt (field s c i) x (entropy s c i x)

def pair : Face.Pair := ⟨state s false i x, state s true i x, Shock.normal, s, mode s⟩

theorem movement : Face.dot (state s c i x).velocity Shock.normal = s := by
  simp +decide [state, traceAt, field, Face.dot, Shock.normal, Fin.sum_univ_three]

theorem traction (j : Axis) : (state s c i x).traction Shock.normal j =
    (if j = 1 then 1 else 0) - Shock.normal j := by
  simp only [Face.Trace.traction, Face.dot, Fin.sum_univ_three, state, traceAt, stress]
  fin_cases j <;> simp +decide [shear, Shock.normal]

theorem energy : (state s c i x).energyFlux Shock.normal s =
    s - distance s x - sign i * drift x := by
  simp only [Face.Trace.energyFlux, Face.Trace.massFlux, movement, sub_self,
    mul_zero, zero_mul, Face.dot, Fin.sum_univ_three, traction]
  simp +decide [state, traceAt, field, Shock.normal, speed]
  ring

theorem material : (pair s i x).MaterialLaw 1 (-1) 0 (wall s) := by
  refine ⟨zero_le_one, movement s false i x, movement s true i x, ?_, ?_, ?_, ?_⟩
  · simp +decide [pair, wall, Face.dot, Shock.normal, Fin.sum_univ_three]
  · intro j
    simp only [pair, traction]
    fin_cases j <;> simp +decide [state, traceAt, field, speed, offset, sign, Shock.normal]
    norm_num
  · intro j
    simp only [pair, traction, sub_self, zero_mul]
  · simp [pair, energy, Face.dot]

theorem transmission : (pair s i x).Laws :=
  ⟨one_pos, one_pos, by simp +decide [pair, Face.dot, Shock.normal, Fin.sum_univ_three],
    material s i x⟩

theorem friction : (pair s i x).slip = 1 := by
  simp +decide [pair, state, mode, traceAt, Face.Pair.slip, Face.dot, Fin.sum_univ_three,
    field, speed, offset, sign]
  ring

end Kasumi.General.Slide
#print axioms Kasumi.General.Slide.movement
#print axioms Kasumi.General.Slide.traction
#print axioms Kasumi.General.Slide.energy
#print axioms Kasumi.General.Slide.material
#print axioms Kasumi.General.Slide.transmission
#print axioms Kasumi.General.Slide.friction
