import ImpactDiffuseFrontShearDisplacement

/-!
Every entry of the velocity and of the nine-component deformation is a derivative of the
corresponding smooth one-sided material chart, including at the interface as a trace.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (Y : X) (k : Slot)

theorem axial_rate :
    HasDerivAt (fun s => chart D P j (ray k Y s) 1)
      (velocity D j 0*basis k 0 + stretchX D j*basis k 1) 0 := by
  have h := Curved.ray_deriv Y k 0
  apply ((h.const_mul D.speed).add
    (((Curved.ray_deriv Y k 1).add (h.const_mul D.m)).const_mul (stretchX D j))).congr_deriv
  change _ = (D.speed+D.m*stretchX D j)*basis k 0 + _
  ring

theorem transverse_rate :
    HasDerivAt (fun s => chart D P j (ray k Y s) 3)
      (basis k 3 + (tilt D P j (chart D P j Y)*basis k 1 +
        velocityZ D P j (chart D P j Y)*basis k 0)) 0 :=
  (Curved.ray_deriv Y k 3).add (offset_derivative D P j Y k)

theorem chart_velocity (i : Axis) :
    HasDerivAt (fun s => chart D P j (ray 0 Y s) i.succ)
      ((body D P j).v (chart D P j Y) i) 0 := by
  fin_cases i
  · apply (axial_rate D P j Y 0).congr_deriv
    simp +decide [basis,Pi.single_apply,body,motion]
  · apply (Curved.ray_deriv Y 0 2).congr_deriv
    simp +decide [basis,Pi.single_apply,body,motion]
  apply (transverse_rate D P j Y 0).congr_deriv
  simp +decide [basis,Pi.single_apply,body,motion]

theorem chart_gradient (i a : Axis) :
    HasDerivAt (fun s => chart D P j (ray a.succ Y s) i.succ)
      ((body D P j).F (chart D P j Y) i a) 0 := by
  fin_cases i
  · apply (axial_rate D P j Y a.succ).congr_deriv
    fin_cases a <;> simp +decide [basis,Pi.single_apply,body,axial,fiber]
  · apply (Curved.ray_deriv Y a.succ 2).congr_deriv
    fin_cases a <;> simp +decide [basis,Pi.single_apply,body,axial,fiber]
  apply (transverse_rate D P j Y a.succ).congr_deriv
  fin_cases a <;> simp +decide [basis,Pi.single_apply,body,axial,fiber]

theorem reference_trace (h : label D Y = 0) :
    chart D P false Y = chart D P true Y ∧ OnPlane D (chart D P j Y) := by
  simp only [chart,h,mul_zero,add_zero,true_and]
  rfl

theorem relative_position :
    level (Curved.shock D.speed) (chart D P j Y) = stretchX D j*label D Y :=
  add_sub_cancel_left _ _

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.axial_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.transverse_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.chart_velocity
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.chart_gradient
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reference_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.relative_position
