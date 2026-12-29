import ImpactMovingLaw
import ImpactMovingAccount

/-! Complete caloric observations. Each individual heat reading, the two
parts of pressure work and the weak observation transform by composition
alone. Measurability and local bounds pass to the new mesh. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set

variable (c : Vec) {I : Type} [Fintype I] {p : Flow.Mesh I} {J : Flow.Loads I}

theorem pressure_edge (J : Flow.Loads I) (e : Flow.Face I) :
    Flow.pressure (loads c J) (edge c e) = Flow.pressure J e := by
  simp only [Flow.pressure,loads_edge,rates]

theorem front_edge (J : Flow.Loads I) (e : Flow.Face I) :
    Flow.front (loads c J) (edge c e) = Flow.front J e := by
  simp only [Flow.front,loads_edge,rates]

theorem sliding_edge (J : Flow.Loads I) (e : Flow.Face I) :
    Flow.sliding (loads c J) (edge c e) = Flow.sliding J e := by
  simp only [Flow.sliding,loads_edge,rates]

theorem faceHeat_edge (J : Flow.Loads I) (e : Flow.Face I) :
    Flow.faceHeat (loads c J) (edge c e) = Flow.faceHeat J e := by
  simp only [Flow.faceHeat,pressure_edge,front_edge,sliding_edge]

theorem measurable_heat (hp : Spatial p) (h : Flow.MeasurableHeat p J) :
    Flow.MeasurableHeat (mesh c p) (loads c J) :=
  ⟨every_nice c h.compression (fun x m => compression_state c x m),every_nice c h.drag (fun x m => drag_state c x m),
    every_nice c h.fluid (fun x m => fluid_state c x m),every_nice c h.solid (fun x m => solid_state c x m),
    regular_faces c hp h.pressure fun e _ => pressure_edge c J e,
    regular_faces c hp h.front fun e _ => front_edge c J e,
    regular_faces c hp h.slip fun e _ => sliding_edge c J e⟩

theorem measurable_heat_iff (hp : Spatial p) :
    Flow.MeasurableHeat (mesh c p) (loads c J) ↔ Flow.MeasurableHeat p J := by
  refine ⟨fun h => ?_,measurable_heat c hp⟩
  simpa only [mesh_cancel,loads_cancel] using measurable_heat (-c) (spatial_mesh c hp) h

theorem observed_mesh (hp : Spatial p) (φ : Scalar) :
    Flow.observed (mesh c p) (φ ∘ pull c) = Flow.observed p φ := by
  simp only [Flow.observed,readout_mesh c hp (current_state c),work_carry]
  rw [pull_integral c (Wedge.work φ (readout p current))]

theorem heat_account (hp : Spatial p) (J : Flow.Loads I) (φ : Scalar) :
    account Flow.volumeHeat (Flow.faceHeat (loads c J)) (mesh c p) (φ ∘ pull c) =
      account Flow.volumeHeat (Flow.faceHeat J) p φ :=
  account_mesh c hp (all_leaves p fun m x => volumeHeat_state c x m)
    (fun e _ => faceHeat_edge c J e) φ

theorem work_mesh (hp : Spatial p) (J : Flow.Loads I) (φ : Scalar) :
    Flow.work (mesh c p) (loads c J) (φ ∘ pull c) = Flow.work p J φ := by
  rw [Flow.work,component_mesh c hp (fun x m => compression_state c x m),
    surface_mesh c hp (fun e _ => pressure_edge c J e)]
  rfl

theorem heats_mesh (hp : Spatial p) (J : Flow.Loads I) (φ : Scalar) :
    Flow.heats (mesh c p) (loads c J) (φ ∘ pull c) = Flow.heats p J φ := by
  rw [Flow.heats,component_mesh c hp (fun x m => drag_state c x m),component_mesh c hp (fun x m => fluid_state c x m),
    component_mesh c hp (fun x m => solid_state c x m),surface_mesh c hp (fun e _ => front_edge c J e),
    surface_mesh c hp (fun e _ => sliding_edge c J e)]
  rfl

theorem readings (hp : Spatial p) (J : Flow.Loads I) (φ : Scalar) :
    Flow.observed (mesh c p) φ = Flow.observed p (φ ∘ pull (-c)) ∧
    Flow.work (mesh c p) (loads c J) φ = Flow.work p J (φ ∘ pull (-c)) ∧
    Flow.heats (mesh c p) (loads c J) φ = Flow.heats p J (φ ∘ pull (-c)) := by
  rw [←observed_mesh c hp,←work_mesh c hp,←heats_mesh c hp,probe_cancel]
  exact ⟨rfl,rfl,rfl⟩

theorem five {A : Set X} (hp : Spatial p) (hc : Flow.SmoothFlux p)
    (h : Flow.CoupledLaw p J A) (hm : Flow.MeasurableHeat p J)
    {φ : Scalar} (ht : Test φ) (hs : Function.support φ ⊆ pull c ⁻¹' A) :
    Flow.observed (mesh c p) φ - Flow.work (mesh c p) (loads c J) φ =
      ∑ i, Flow.heats p J (φ ∘ pull (-c)) i := by
  rw [Flow.five (smooth_mesh c hc) (coupled c hp h) (measurable_heat c hp hm) ht hs,
    (readings c hp J φ).2.2]

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.pressure_edge
#print axioms Kasumi.Impact.Atlas.Boost.front_edge
#print axioms Kasumi.Impact.Atlas.Boost.sliding_edge
#print axioms Kasumi.Impact.Atlas.Boost.faceHeat_edge
#print axioms Kasumi.Impact.Atlas.Boost.measurable_heat
#print axioms Kasumi.Impact.Atlas.Boost.measurable_heat_iff
#print axioms Kasumi.Impact.Atlas.Boost.observed_mesh
#print axioms Kasumi.Impact.Atlas.Boost.heat_account
#print axioms Kasumi.Impact.Atlas.Boost.work_mesh
#print axioms Kasumi.Impact.Atlas.Boost.heats_mesh
#print axioms Kasumi.Impact.Atlas.Boost.readings
#print axioms Kasumi.Impact.Atlas.Boost.five
