import ImpactDiffuseFrontShearImpulse
import ImpactDiffuseFrontShearGeometry

/-!
All differential laws on the open sides. Total energy accounts for both the rate of stored
shear energy and the mechanical power of the elastic stress. There is no volume source.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

theorem energy_zero : divergence (total (body D P j)) x = 0 := by
  have hr := Coupled.residual (body_regular D P j x) 0 0
  simp [thermal_zero,no_work,no_loss,Coupled.defect,impulse_zero,continuity,kinematics,contract] at hr
  exact hr.symm

theorem equations : Equations (body D P j) x 0 0 :=
  ⟨body_regular D P j x,physical_volume D j x,le_rfl,le_rfl,continuity D P j x,
    fun i => by simpa using impulse_zero D P j x i,energy_zero D P j x,kinematics D P j x⟩

theorem row_zero (q : Flow.Qty) : divergence (Flow.row (body D P j) q) x = 0 := by
  rw [Flow.rates (equations D P j x) (solenoidal D P j x)]
  cases q <;> simp [Flow.production,no_work,no_loss]

theorem interior : Flow.Interior (region D P j) x := by
  have h : PhaseDrag.Law (0 : Unit → Unit → ℝ) := ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩
  refine ⟨⟨h,h,fun i => ?_⟩,fun _ => solenoidal D P j x⟩
  have hr : resistance (region D P j) x i = 0 := by
    funext k
    simp [region,resistance,PhaseDrag.force,PhaseDrag.lap]
  have he : energySource (region D P j) x i = 0 := by simp [region,energySource,PhaseDrag.lap]
  rw [hr,he]
  exact equations D P j x

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.energy_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.equations
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.row_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.interior
