import ImpactDiffuseFrontShearWeighted
import ImpactDiffuseFrontShearPeak

/-!
Projected potential-vorticity balance. The surface source is the signed vorticity throughput
times the transverse derivative of the specific entropy jump. Its temperature-weighted
counterpart has zero source. Neither source is a caloric heating channel.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def potentialCurrent := weighted D P (entropySlope D)
def potentialSource := sourceWeight D P (entropySlope D)
def temperatureCurrent (j : Bool) (k : Slot) (z : X) :=
  (body D P j).θ z * potentialCurrent D P j k z

theorem potential_time :
    potentialCurrent D P j 0 x = (body D P j).ρ x * pv D P j x := by
  rw [pv_formula,volume_eq,potentialCurrent,weighted,vortex,if_pos rfl]
  change _ = (stretchX D j)⁻¹ * _
  rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ (stretch_pos D j).ne',one_mul,mul_comm]

theorem potential_weak :
    Weak (readout (halves D) (potentialCurrent D P))
      (area (Curved.shock D.speed) (potentialSource D P)) :=
  weighted_balance D P _ (entropySlope_continuous D)

theorem source_law (y : Vec) :
    potentialSource D P y =
      throughput D P j (face (Curved.shock D.speed) y)/D.m *
        deriv (fun u => entropyGain D ![y 0,u,y 2]) (y 1) := by
  rw [passage_law D P j _ (on_face D y),Curved.shock_face,(gain_derivative D _ _ _).deriv]
  change (entropySlope D true (y 1)-entropySlope D false (y 1))*deriv (frontVelocity D P) (y 0) =
    deriv (frontVelocity D P) (y 0) / D.m * _
  rw [← mul_assoc,div_mul_cancel₀ _ D.m_pos.ne',mul_comm]

theorem source_iff (y : Vec) :
    potentialSource D P y = 0 ↔ throughput D P j (face (Curved.shock D.speed) y) = 0 := by
  rw [passage_law D P j _ (on_face D y),Curved.shock_face,potentialSource,sourceWeight,
    mul_eq_zero,or_iff_right (entropySlope_jump D (y 1)).ne']
  rfl

theorem temperature_current :
    temperatureCurrent D P = weighted D P (fun _ y => D.B*thermalSlope D y) := by
  funext i k z
  rw [temperatureCurrent,potentialCurrent,weighted,weighted,←mul_assoc,temperature_gradient]

theorem temperature_weak : Weak (readout (halves D) (temperatureCurrent D P)) 0 := by
  have hc : Continuous (thermalSlope D) := by
    rw [show thermalSlope D = deriv (temp D false) from
      funext fun t => (thermal_derivative D false t).deriv.symm]
    exact (regular_temp D false).continuous_deriv le_rfl
  have h := weighted_balance D P (fun _ y => D.B*thermalSlope D y)
    (fun _ => continuous_const.mul hc)
  have he : area (Curved.shock D.speed) (sourceWeight D P (fun _ y => D.B*thermalSlope D y)) = 0 := by
    funext φ
    simp [area,sourceWeight]
  rw [he] at h
  rw [temperature_current]
  exact h

theorem pulse_source (b Ω ε : ℝ) (he : 0 < ε) (ho : Ω ≠ 0) (y : Vec) :
    potentialSource D (passing D b Ω ε) y ≠ 0 :=
  mt (source_iff D _ false y).mp (through_nonzero D b Ω ε _ _ he ho (on_face D y))

theorem balanced_zero (b Ω ε : ℝ) (y : Vec) :
    potentialSource D (balanced D b Ω ε) y = 0 :=
  (source_iff D _ false y).mpr (balanced_cancel D _ _ _ _ _ (on_face D y)).1

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.potential_time
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.potential_weak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.source_law
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.source_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.temperature_current
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.temperature_weak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_source
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.balanced_zero
