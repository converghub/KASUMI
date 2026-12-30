import ImpactDiffuseFrontShearPopulation

/-!
The full five-channel balance is invariant under this pair of transverse waves. Only the shock
channel is active. The compression work and the irreversible heat are nevertheless strictly
positive at the front for every allowed material.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (G : Plane → ℝ) (φ : Scalar)

open Flow Calorimetry

theorem no_component (V : State Unit → Scalar) (h : ∀ j, V (region D P j) = 0) :
    component (mesh D P) V φ = 0 := by
  have hv : bulk (mesh D P) V = 0 := by
    funext x
    simp only [mesh,bulk,select]
    split <;> rw [h]
  rw [component,hv]
  simp [volumeTerm]

theorem work_same : Flow.work (mesh D P) (loads (experiment D P) G) φ =
    Flow.work (DiffuseFront.mesh D) (loads (DiffuseFront.experiment D) G) φ := by
  rw [Flow.work,Flow.work,no_component D P φ _ (fun j => (no_sources D P j).1),
    DiffuseFront.no_component D _ (fun j => (DiffuseFront.no_sources D j).1)]
  simp only [mesh,DiffuseFront.mesh,surface_split,surface_leaf,zero_add,
    Function.comp_def,pressure,loads,alter,experiment,DiffuseFront.experiment,sites,loading,
    point,meet]

theorem inactive (j : Fin 4) : heats (mesh D P) (loads (experiment D P) G) φ j.succ = 0 := by
  rw [loads,other_eq]
  change heats _ (loading D) φ j.succ = _
  have hq : sliding (loading D) = 0 := by
    funext e
    simp [sliding,loading,rates,physical]
  rw [heats,hq,surface_zero,no_component D P φ drag (fun i => (no_sources D P i).2.1),
    no_component D P φ fluid (fun i => (no_sources D P i).2.2.1),
    no_component D P φ solid (fun i => (no_sources D P i).2.2.2)]
  fin_cases j <;> rfl

theorem heats_same :
    heats (mesh D P) (loads (experiment D P) G) φ =
      heats (DiffuseFront.mesh D) (loads (DiffuseFront.experiment D) G) φ := by
  funext i
  cases i using Fin.cases with
  | zero => exact heat_same D P φ G
  | succ j =>
    rw [inactive,loads,other_eq]
    exact (DiffuseFront.inactive D φ j).symm

theorem input_same (s : Sensor (experiment D P)) :
    physicalInput (mesh D P) s.φ = physicalInput (DiffuseFront.mesh D) s.φ := by
  have hl := (balance (base_observable (experiment D P)) s).2.1
  have hr := (balance (base_observable (DiffuseFront.experiment D)) (erase D P s)).2.1
  refine hl.trans (Eq.trans ?_ hr.symm)
  exact congrArg₂ (· + ·) (work_same D P (energy D) s.φ)
    (congrArg (fun f : Fin 5 → ℝ => ∑ i, f i) (heats_same D P (energy D) s.φ))

theorem thermal_input (a b : ℝ) :
    physicalInput (mesh D P) (sensor D P a b).φ = D.input * max (b-a) 0 := by
  rw [input_same]
  exact DiffuseFront.thermal_input D a b

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.no_component
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.work_same
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.inactive
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.heats_same
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.input_same
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.thermal_input
