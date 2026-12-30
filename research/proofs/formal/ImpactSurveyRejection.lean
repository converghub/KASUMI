import ImpactSurveyCancellation
import ImpactSurveyLong

/-! Executable checks of the boundary of the guarantee. Relabelling a grid, reversing the time regime or claiming a smaller uniform budget is detectable. No signal truth test is inferred from these checks. -/
noncomputable section
namespace Kasumi.Impact.Port.SurveyApp
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas Atlas.Cylinder
open Rail.AppMaterial (Inputs Legal rig vessel)
open TrackingLens (amount amount_pos duration_pos duration_le signal app_response rate rate_mem)
open Design (Grid Channel)

variable {z : Inputs} (e : Legal z) {q p r t : ℝ} {m n j : ℕ}


set_option maxHeartbeats 4800000
set_option maxRecDepth 16384

open Case06a9dba223a437ceab24 (archive)

theorem wrong_grid :
    check Case06a9dba223a437ceab24.data {archive with target := ⟨4,7,2,by decide,by decide⟩} = false := by
  decide +kernel

theorem wrong_time :
    check Case06a9dba223a437ceab24.data {archive with
      thermal := Function.update archive.thermal 3 {(archive.thermal 3) with T := 1/10}} = false := by
  decide +kernel

theorem wrong_replay :
    check Case06a9dba223a437ceab24.data {archive with
      mixed := Function.update archive.mixed 4 {(archive.mixed 4) with place := some ⟨1,64,1⟩}} = false := by
  decide +kernel

theorem wrong_regime :
    check Case931acd85d784df76c2a9.data
      {Case931acd85d784df76c2a9.archive with retained := true} = false := by
  decide +kernel

theorem wrong_thermal :
    check Case06a9dba223a437ceab24.data {archive with thermalLimit := 1/6000000000} = false := by
  decide +kernel

theorem wrong_mixed :
    check Case06a9dba223a437ceab24.data {archive with mixedLimit := 1/6000000000} = false := by
  decide +kernel

theorem negative_radius :
    check Case06a9dba223a437ceab24.data {archive with
      stops := Function.update archive.stops 0 {(archive.stops 0) with radius := -1}} = false := by
  decide +kernel

end Kasumi.Impact.Port.SurveyApp
#print axioms Kasumi.Impact.Port.SurveyApp.wrong_grid
#print axioms Kasumi.Impact.Port.SurveyApp.wrong_time
#print axioms Kasumi.Impact.Port.SurveyApp.wrong_replay
#print axioms Kasumi.Impact.Port.SurveyApp.wrong_regime
#print axioms Kasumi.Impact.Port.SurveyApp.wrong_thermal
#print axioms Kasumi.Impact.Port.SurveyApp.wrong_mixed
#print axioms Kasumi.Impact.Port.SurveyApp.negative_radius
