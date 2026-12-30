import ImpactDiffuseFrontExperiment
import ImpactPopulationDiffuse

/-!
The shock population of every window is diffuse. No regularity, support or positivity
hypothesis is needed for the null-set statements.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry
open Observation (hidden)

variable (D : Regime) (φ : Scalar)

theorem transport_formula : recorded (experiment D) φ =
    Calorimetry.transport (fun y => D.m * φ (face (Curved.shock D.speed) y)) (projection D) := by
  simp only [recorded,experiment,mesh,population,zero_add,captured,corner,
    Fintype.sum_unique]
  congr 1
  funext y
  simp [carrierMass,sites,abs_of_pos D.m_pos]

theorem projection_fiber (p : Plane) :
    (volume : Measure Vec) (projection D ⁻¹' {p}) = 0 := by
  rcases (projection D ⁻¹' {p}).eq_empty_or_nonempty with h|⟨u,hu⟩
  · rw [h,measure_empty]
  change hiddenState D (u 1) = p at hu
  rw [volume_pi]
  apply measure_mono_null _ (Measure.pi_eval_preimage_null
    (fun _ : Axis => (volume : Measure ℝ)) (i:=1) (measure_singleton (u 1)))
  intro z hz
  exact hidden_injective D ((show hiddenState D (z 1) = p from hz).trans hu.symm)

theorem atomless : NoAtoms (recorded (experiment D) φ) := by
  refine ⟨fun p => ?_⟩
  rw [transport_formula,Calorimetry.transport,
    Measure.map_apply (projected D).measurable (measurableSet_singleton _)]
  exact withDensity_absolutelyContinuous _ _ (projection_fiber D p)

theorem hidden_population :
    (recorded (experiment D) φ).restrict (hidden positive (occupied D)) = recorded (experiment D) φ := by
  rw [transport_formula,Calorimetry.transport]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (projected D).measurable.aemeasurable (p:=fun p => p ∈ hidden positive (occupied D))
    (Observation.hidden_open positive_open).measurableSet).mpr
  exact Eventually.of_forall fun y => unseen D (y 1)

variable (P : Protocol (experiment D)) (s : Gauge (experiment D))

theorem criterion :
    (∀ G, observable (experiment D) G → logbook P G = logbook P (energy D) →
      display s G = display s (energy D)) ↔
    Observation.Recovered (panel P s) (contrast P none) (matrix P) (hidden positive (occupied D)) := by
  haveI : ∀ i, NoAtoms (panel P s i) := fun _ => atomless D _
  exact diffuse P s

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.transport_formula
#print axioms Kasumi.Impact.Atlas.DiffuseFront.projection_fiber
#print axioms Kasumi.Impact.Atlas.DiffuseFront.atomless
#print axioms Kasumi.Impact.Atlas.DiffuseFront.hidden_population
#print axioms Kasumi.Impact.Atlas.DiffuseFront.criterion
