import EvolveMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A parallel continuum shear on a prestrained Kelvin–Voigt solid
(y ≤ 0) and an interpenetrating pair of viscous phases (y ≥ 0).
The velocities are tangential to the interface. Each formula is extended
past the interface to compute one-sided traces from smooth functions.
The solid has density 1, shear modulus 2 and viscosity 1. Each fluid
has density and viscosity 1/2. All powers are per unit volume except
the two contact powers, which are per unit interface area. -/
noncomputable section
namespace Kasumi.Reaction.Layer
open Real

def E (t : ℝ) := Real.exp (-t)
def vs (t y : ℝ) := E t * Real.exp y
def strain (t y : ℝ) := -vs t y
def v1 (t y : ℝ) := E t * (Real.cos y / 2 - Real.sin y + 1/4)
def v2 (t y : ℝ) := E t * (Real.cos y / 2 - Real.sin y - 1/4)

def ts (t y : ℝ) := 2 * strain t y + deriv (vs t) y
def t1 (t y : ℝ) := deriv (v1 t) y / 2
def t2 (t y : ℝ) := deriv (v2 t) y / 2

def gradient (t y : ℝ) := E t * (-sin y / 2 - cos y)

theorem decay (t : ℝ) : HasDerivAt E (-E t) t := by
  simpa [E] using (hasDerivAt_id' t).neg.exp

theorem solid_space (t y : ℝ) : HasDerivAt (vs t) (vs t y) y :=
  (Real.hasDerivAt_exp y).const_mul (E t)

theorem solid_rate (t y : ℝ) : HasDerivAt (fun s => vs s y) (-vs t y) t := by
  simpa only [vs,neg_mul] using (decay t).mul_const (exp y)

theorem strain_rate (t y : ℝ) :
    HasDerivAt (fun s => strain s y) (deriv (vs t) y) t := by
  rw [(solid_space t y).deriv]
  simpa only [strain,neg_neg] using (solid_rate t y).neg

theorem first_space (t y : ℝ) : HasDerivAt (v1 t) (gradient t y) y :=
  ((((Real.hasDerivAt_cos y).div_const 2).sub (Real.hasDerivAt_sin y)).add_const
    (1/4)).const_mul (E t)

theorem second_space (t y : ℝ) : HasDerivAt (v2 t) (gradient t y) y :=
  ((((Real.hasDerivAt_cos y).div_const 2).sub (Real.hasDerivAt_sin y)).sub_const
    (1/4)).const_mul (E t)

theorem first_rate (t y : ℝ) : HasDerivAt (fun s => v1 s y) (-v1 t y) t := by
  simpa only [v1,neg_mul] using (decay t).mul_const (cos y / 2 - sin y + 1/4)

theorem second_rate (t y : ℝ) : HasDerivAt (fun s => v2 s y) (-v2 t y) t := by
  simpa only [v2,neg_mul] using (decay t).mul_const (cos y / 2 - sin y - 1/4)

theorem solid_stress (t y : ℝ) : ts t y = -vs t y := by
  rw [ts,(solid_space t y).deriv,strain]
  ring

theorem fluid_stress1 (t y : ℝ) : t1 t y = gradient t y / 2 := by
  rw [t1,(first_space t y).deriv]

theorem fluid_stress2 (t y : ℝ) : t2 t y = gradient t y / 2 := by
  rw [t2,(second_space t y).deriv]

theorem solid_force (t y : ℝ) : HasDerivAt (ts t) (-vs t y) y := by
  rw [show ts t = (fun z => -vs t z) from funext (solid_stress t)]
  exact (solid_space t y).neg

theorem gradient_rate (t y : ℝ) :
    HasDerivAt (gradient t) (E t * (-cos y / 2 - -sin y)) y :=
  (((Real.hasDerivAt_sin y).neg.div_const 2).sub (Real.hasDerivAt_cos y)).const_mul (E t)

theorem first_force (t y : ℝ) :
    HasDerivAt (t1 t) (E t * (-cos y / 2 - -sin y) / 2) y := by
  rw [show t1 t = (fun z => gradient t z / 2) from funext (fluid_stress1 t)]
  exact (gradient_rate t y).div_const 2

theorem second_force (t y : ℝ) :
    HasDerivAt (t2 t) (E t * (-cos y / 2 - -sin y) / 2) y := by
  rw [show t2 t = (fun z => gradient t z / 2) from funext (fluid_stress2 t)]
  exact (gradient_rate t y).div_const 2

theorem momentum_s (t y : ℝ) : deriv (fun s => vs s y) t = deriv (ts t) y :=
  (solid_rate t y).deriv.trans (solid_force t y).deriv.symm

theorem momentum_1 (t y : ℝ) :
    deriv (fun s => v1 s y) t / 2 = deriv (t1 t) y + (v2 t y - v1 t y) / 4 := by
  rw [(first_rate t y).deriv,(first_force t y).deriv]
  unfold v1 v2
  ring

theorem momentum_2 (t y : ℝ) :
    deriv (fun s => v2 s y) t / 2 = deriv (t2 t) y + (v1 t y - v2 t y) / 4 := by
  rw [(second_rate t y).deriv,(second_force t y).deriv]
  unfold v1 v2
  ring

/-- At every solid label, elastic and viscous forces oppose each other.
The elastic term has twice the magnitude of the viscous term. -/
theorem active_elasticity (t y : ℝ) :
    deriv (fun z => 2 * strain t z) y = -2 * vs t y ∧
    deriv (fun z => deriv (vs t) z) y = vs t y ∧
    deriv (fun s => vs s y) t < 0 := by
  have he := ((solid_space t y).neg.const_mul 2).deriv
  rw [show (fun z => deriv (vs t) z) = vs t from funext fun z => (solid_space t z).deriv]
  refine ⟨?_,(solid_space t y).deriv,?_⟩
  · simpa only [strain,mul_neg,neg_mul] using he
  · rw [(solid_rate t y).deriv]
    exact neg_neg_of_pos (mul_pos (exp_pos _) (exp_pos _))

theorem traction (t : ℝ) : ts t 0 = t1 t 0 + t2 t 0 := by
  simp only [solid_stress,fluid_stress1,fluid_stress2,gradient,vs,exp_zero,cos_zero,sin_zero]
  ring

theorem slip_law (t : ℝ) :
    t1 t 0 = 2 * (v1 t 0 - vs t 0) ∧
    t2 t 0 = 2/3 * (v2 t 0 - vs t 0) := by
  simp only [fluid_stress1,fluid_stress2,gradient,vs,v1,v2,exp_zero,cos_zero,sin_zero]
  constructor <;> ring

theorem fluid_response (t : ℝ) :
    deriv (fun s => v1 s 0) t < 0 ∧ deriv (fun s => v2 s 0) t < 0 ∧
    deriv (v1 t) 0 = -E t ∧ deriv (v2 t) 0 = -E t := by
  rw [(first_rate t 0).deriv,(second_rate t 0).deriv,
    (first_space t 0).deriv,(second_space t 0).deriv]
  simp only [gradient,v1,v2,sin_zero,cos_zero]
  have hp : 0 < E t := exp_pos _
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> ring


def solidHeat (t y : ℝ) := (deriv (vs t) y)^2
def fluidHeat (t y : ℝ) := ((deriv (v1 t) y)^2 + (deriv (v2 t) y)^2) / 2
def dragHeat (t y : ℝ) := (v1 t y - v2 t y)^2 / 4
def slipHeat (t : ℝ) := 2 * (vs t 0 - v1 t 0)^2 + 2/3 * (vs t 0 - v2 t 0)^2

def solidMechanical (t y : ℝ) := (vs t y)^2 / 2 + (strain t y)^2
def fluidMechanical (t y : ℝ) := ((v1 t y)^2 + (v2 t y)^2) / 4
def solidFlux (t y : ℝ) := ts t y * vs t y
def fluidFlux (t y : ℝ) := t1 t y * v1 t y + t2 t y * v2 t y

theorem interface_power (t : ℝ) :
    -solidFlux t 0 = (E t)^2 ∧ -fluidFlux t 0 = (E t)^2/2 ∧
    slipHeat t = (E t)^2/2 := by
  simp only [solidFlux,fluidFlux,solid_stress,fluid_stress1,fluid_stress2,
    slipHeat,gradient,vs,v1,v2,exp_zero,cos_zero,sin_zero]
  constructor
  · ring
  constructor <;> ring

theorem transfer (t : ℝ) :
    -solidFlux t 0 = -fluidFlux t 0 + slipHeat t ∧
    0 < -fluidFlux t 0 ∧ 0 < slipHeat t := by
  obtain ⟨hs,hf,hq⟩ := interface_power t
  rw [hs,hf,hq]
  have hp : 0 < E t := exp_pos _
  exact ⟨by ring,by positivity,by positivity⟩

theorem drag_value (t y : ℝ) : dragHeat t y = E t ^ 2 / 16 := by
  unfold dragHeat v1 v2
  ring

theorem pointwise_heat (t y : ℝ) :
    0 < solidHeat t y ∧ 0 < dragHeat t y ∧ 0 ≤ fluidHeat t y ∧ 0 < fluidHeat t 0 := by
  have hp : 0 < E t := exp_pos _
  rw [drag_value,solidHeat,(solid_space t y).deriv,vs,fluidHeat,fluidHeat,
    (fluid_response t).2.2.1,(fluid_response t).2.2.2]
  simp only [neg_sq]
  refine ⟨?_,?_,?_,?_⟩ <;> positivity

theorem solid_energy (t y : ℝ) :
    deriv (fun s => solidMechanical s y) t + solidHeat t y = deriv (solidFlux t) y := by
  have ht := (((solid_rate t y).pow 2).div_const 2).add ((strain_rate t y).pow 2)
  have hy := (solid_force t y).mul (solid_space t y)
  unfold solidMechanical solidHeat solidFlux
  rw [ht.deriv,hy.deriv,(solid_space t y).deriv,solid_stress,strain]
  ring

theorem fluid_energy (t y : ℝ) :
    deriv (fun s => fluidMechanical s y) t + fluidHeat t y + dragHeat t y =
      deriv (fluidFlux t) y := by
  have ht := (((first_rate t y).pow 2).add ((second_rate t y).pow 2)).div_const 4
  have hy := ((first_force t y).mul (first_space t y)).add
    ((second_force t y).mul (second_space t y))
  unfold fluidMechanical fluidHeat dragHeat fluidFlux
  rw [ht.deriv,hy.deriv,(first_space t y).deriv,(second_space t y).deriv,
    fluid_stress1,fluid_stress2]
  unfold v1 v2
  ring

/-- Heating is integrated at fixed material depth. Each source decays as
exp(-2t). These are internal-energy increments with no conduction. -/
def clock (t : ℝ) := (1 - (E t)^2) / 2

def solidThermal (t y : ℝ) := clock t * exp y ^ 2
def fluidThermal (t y : ℝ) := clock t * ((-sin y / 2 - cos y)^2 + 1/16)
def surfaceThermal (t : ℝ) := clock t / 2

theorem clock_rate (t : ℝ) : HasDerivAt clock (E t ^ 2) t := by
  refine ((((decay t).pow 2).const_sub 1).div_const 2).congr_deriv ?_
  ring

theorem solid_thermal_rate (t y : ℝ) :
    HasDerivAt (fun s => solidThermal s y) (solidHeat t y) t := by
  refine ((clock_rate t).mul_const _).congr_deriv ?_
  rw [solidHeat,(solid_space t y).deriv,vs,mul_pow]

theorem fluid_thermal_rate (t y : ℝ) :
    HasDerivAt (fun s => fluidThermal s y) (fluidHeat t y + dragHeat t y) t := by
  refine ((clock_rate t).mul_const _).congr_deriv ?_
  rw [fluidHeat,(first_space t y).deriv,(second_space t y).deriv,drag_value,gradient]
  ring

theorem surface_thermal_rate (t : ℝ) :
    HasDerivAt surfaceThermal (slipHeat t) t := by
  rw [(interface_power t).2.2]
  exact (clock_rate t).div_const 2

/-- Local total energy, with a separate surface balance carrying exactly
the jump in mechanical energy flux. -/
theorem total_balance (t y : ℝ) :
    deriv (fun s => solidMechanical s y + solidThermal s y) t = deriv (solidFlux t) y ∧
    deriv (fun s => fluidMechanical s y + fluidThermal s y) t = deriv (fluidFlux t) y ∧
    deriv surfaceThermal t = fluidFlux t 0 - solidFlux t 0 := by
  have hs : DifferentiableAt ℝ (fun s => solidMechanical s y) t :=
    ((((solid_rate t y).pow 2).div_const 2).add ((strain_rate t y).pow 2)).differentiableAt
  have hf : DifferentiableAt ℝ (fun s => fluidMechanical s y) t :=
    ((((first_rate t y).pow 2).add ((second_rate t y).pow 2)).div_const 4).differentiableAt
  refine ⟨?_,?_,?_⟩
  · exact (hs.hasDerivAt.add (solid_thermal_rate t y)).deriv.trans (solid_energy t y)
  · exact (hf.hasDerivAt.add (fluid_thermal_rate t y)).deriv.trans
      ((add_assoc _ _ _).symm.trans (fluid_energy t y))
  · rw [(surface_thermal_rate t).deriv]
    linarith only [(transfer t).1]

end Kasumi.Reaction.Layer
end

#print axioms Kasumi.Reaction.Layer.decay
#print axioms Kasumi.Reaction.Layer.solid_space
#print axioms Kasumi.Reaction.Layer.solid_rate
#print axioms Kasumi.Reaction.Layer.strain_rate
#print axioms Kasumi.Reaction.Layer.first_space
#print axioms Kasumi.Reaction.Layer.second_space
#print axioms Kasumi.Reaction.Layer.first_rate
#print axioms Kasumi.Reaction.Layer.second_rate
#print axioms Kasumi.Reaction.Layer.solid_stress
#print axioms Kasumi.Reaction.Layer.fluid_stress1
#print axioms Kasumi.Reaction.Layer.fluid_stress2
#print axioms Kasumi.Reaction.Layer.solid_force
#print axioms Kasumi.Reaction.Layer.gradient_rate
#print axioms Kasumi.Reaction.Layer.first_force
#print axioms Kasumi.Reaction.Layer.second_force
#print axioms Kasumi.Reaction.Layer.momentum_s
#print axioms Kasumi.Reaction.Layer.momentum_1
#print axioms Kasumi.Reaction.Layer.momentum_2
#print axioms Kasumi.Reaction.Layer.active_elasticity
#print axioms Kasumi.Reaction.Layer.traction
#print axioms Kasumi.Reaction.Layer.slip_law
#print axioms Kasumi.Reaction.Layer.fluid_response
#print axioms Kasumi.Reaction.Layer.interface_power
#print axioms Kasumi.Reaction.Layer.transfer
#print axioms Kasumi.Reaction.Layer.drag_value
#print axioms Kasumi.Reaction.Layer.pointwise_heat
#print axioms Kasumi.Reaction.Layer.solid_energy
#print axioms Kasumi.Reaction.Layer.fluid_energy
#print axioms Kasumi.Reaction.Layer.clock_rate
#print axioms Kasumi.Reaction.Layer.solid_thermal_rate
#print axioms Kasumi.Reaction.Layer.fluid_thermal_rate
#print axioms Kasumi.Reaction.Layer.surface_thermal_rate
#print axioms Kasumi.Reaction.Layer.total_balance
