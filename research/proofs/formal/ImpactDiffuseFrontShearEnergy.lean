import ImpactDiffuseFrontShearOrdering

/-!
Mechanical power above the unsheared solution, computed from its actual eighteen-row currents.
The normal energy-flux increment splits into two positive contributions in the shock frame.
The thermal current sees no corresponding normal increment.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def increment (S : ℝ) :=
  Interface.normal (total (body D P j)) x ν S -
    Interface.normal (total (DiffuseFront.body D j)) x ν S

theorem mechanical (S : ℝ) :
    increment D P j x S =
      ((velocity D j 0-S)/stretchX D j)*(D.k*tilt D P j x^2+velocityZ D P j x^2)/2 -
        D.k*tilt D P j x*velocityZ D P j x := by
  have hg := Calorimetry.base_law (DiffuseFront.experiment D)
  change Interface.normal (Flow.row (body D P j) .energy) x ν S -
    Interface.normal (Flow.row (DiffuseFront.body D j) .energy) x ν S = _
  rw [calibrated_flux D P j x S hg,DiffuseFront.calibrated_flux D j x hg S]
  simp +decide [fluxX,totalX,forceX,fiber,motion,columnX,velocity,dot,Fin.sum_univ_three,
    ν,crossingX,loadX]
  ring

theorem advected_heat (S : ℝ) :
    Interface.normal (thermal (body D P j)) x ν S =
      Interface.normal (thermal (DiffuseFront.body D j)) x ν S := by
  rw [Interface.normal_thermal,Interface.normal_thermal]
  simp [Interface.rate,body,DiffuseFront.body,motion,ν,dot,Fin.sum_univ_three]

theorem wave_power (f g : ℝ) :
    D.m*(D.k*(f+g)^2+(D.c*(g-f))^2)/2 - D.k*(f+g)*(D.c*(g-f)) =
      D.k*(fast D*f^2 + slow D*g^2) := by
  unfold Regime.k fast slow
  ring

def transmittedPower (t : ℝ) :=
  D.k*(fast D*(P.plus.value t)^2 + slow D*(P.minus.value t)^2)

theorem power_trace (hx : OnPlane D x) :
    increment D P j x D.speed = transmittedPower D P (x 0) := by
  rw [mechanical,trace_relative,mul_div_cancel_right₀ _ (stretch_pos D j).ne',
    (trace_values D P j x hx).1,(trace_values D P j x hx).2]
  exact wave_power D _ _

theorem nonnegative (t : ℝ) : 0 ≤ transmittedPower D P t :=
  mul_nonneg D.k_pos.le (add_nonneg (mul_nonneg (fast_pos D).le (sq_nonneg _))
    (mul_nonneg (slow_pos D).le (sq_nonneg _)))

theorem positive_power (t : ℝ) (h : P.plus.value t ≠ 0 ∨ P.minus.value t ≠ 0) :
    0 < transmittedPower D P t := by
  apply mul_pos D.k_pos
  rcases h with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (fast_pos D) (sq_pos_of_ne_zero h))
      (mul_nonneg (slow_pos D).le (sq_nonneg _))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (fast_pos D).le (sq_nonneg _))
    (mul_pos (slow_pos D) (sq_pos_of_ne_zero h))

theorem no_power_defect (hx : OnPlane D x) :
    increment D P true x D.speed = increment D P false x D.speed := by
  rw [power_trace D P true x hx,power_trace D P false x hx]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mechanical
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.advected_heat
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.wave_power
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.power_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.nonnegative
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.positive_power
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.no_power_defect
