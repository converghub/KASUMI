import ImpactReinforcedResidual
import ImpactAtlasEstimate

/-! Reinforcement preserves each of the five channels for any test,
including signed tests and cell indicators. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

variable {I : Type} {S : Material} {p : Flow.Mesh I} {J J' : Flow.Loads I}

theorem components {V : Flow.State I → Scalar} (S : Material) (p : Flow.Mesh I)
    (h : ∀ m, V (state S m) = V m) : Flow.component (mesh S p) V = Flow.component p V := by
  unfold Flow.component bulk
  simp only [select_mesh,h]

theorem surfaces {F F' : Flow.Face I → ℝ} (hp : Every (Fits S) p)
    (h : ∀ e, F' (edge S e) = F e) : surface (mesh S p) F' = surface p F :=
  account_eq hp (fun _ _ => rfl) (fun e _ _ => h e)

variable [Fintype I]

theorem pressure (hj : Preserves S J J') (e : Flow.Face I) :
    Flow.pressure J' (edge S e) = Flow.pressure J e := by
  rw [Flow.pressure,hj]
  rfl

theorem front (hj : Preserves S J J') (e : Flow.Face I) :
    Flow.front J' (edge S e) = Flow.front J e := by
  rw [Flow.front,hj]
  rfl

theorem sliding (hj : Preserves S J J') (e : Flow.Face I) :
    Flow.sliding J' (edge S e) = Flow.sliding J e := by
  rw [Flow.sliding,hj]
  rfl

theorem summed (hp : Every (Fits S) p) (q : Flow.Qty) :
    readout (mesh S p) (Flow.summed q) = readout p (Flow.summed q) := by
  apply readout_eq hp
  intro m hm
  funext k x
  simp only [Flow.summed,flux_eq hm]

theorem observed (hp : Every (Fits S) p) : Flow.observed (mesh S p) = Flow.observed p := by
  have he : readout (mesh S p) current = readout p current :=
    readout_eq hp (fun _ _ => rfl)
  funext ψ
  rw [Flow.observed,he]
  rfl

theorem work (hp : Every (Fits S) p) (hj : Preserves S J J') :
    Flow.work (mesh S p) J' = Flow.work p J := by
  funext φ
  rw [Flow.work,components (V := compression) S p (fun _ => rfl),surfaces hp (pressure hj)]
  rfl

theorem heats (hp : Every (Fits S) p) (hj : Preserves S J J') :
    Flow.heats (mesh S p) J' = Flow.heats p J := by
  funext φ
  rw [Flow.heats,surfaces hp (front hj),surfaces hp (sliding hj),
    components (V := drag) S p (fun _ => rfl),components (V := Flow.fluid) S p (fun _ => rfl),
    components (V := Flow.solid) S p (fun _ => rfl)]
  rfl

theorem mismatch (hp : Every (Fits S) p) (hj : Preserves S J J') :
    Flow.mismatch (mesh S p) J' = Flow.mismatch p J := by
  funext ψ
  rw [Flow.mismatch,observed hp,work hp hj,heats hp hj]
  rfl

theorem budget (hp : Every (Fits S) p) (hj : Preserves S J J') :
    Flow.budget (mesh S p) J' = Flow.budget p J := by
  apply certificate_eq hp (fun _ _ => rfl) (fun _ _ => rfl)
  intro e
  rw [Flow.faceHeat,pressure hj,front hj,sliding hj]
  rfl

theorem measurable (hp : Every (Fits S) p) (hj : Preserves S J J')
    (h : Flow.MeasurableHeat p J) : Flow.MeasurableHeat (mesh S p) J' :=
  ⟨every_mesh hp h.compression (fun _ _ h₀ => h₀),every_mesh hp h.drag (fun _ _ h₀ => h₀),
    every_mesh hp h.fluid (fun _ _ h₀ => h₀),every_mesh hp h.solid (fun _ _ h₀ => h₀),
    faces_mesh h.pressure (pressure hj),faces_mesh h.front (front hj),
    faces_mesh h.slip (sliding hj)⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.components
#print axioms Kasumi.Impact.Atlas.Reinforced.surfaces
#print axioms Kasumi.Impact.Atlas.Reinforced.pressure
#print axioms Kasumi.Impact.Atlas.Reinforced.front
#print axioms Kasumi.Impact.Atlas.Reinforced.sliding
#print axioms Kasumi.Impact.Atlas.Reinforced.summed
#print axioms Kasumi.Impact.Atlas.Reinforced.observed
#print axioms Kasumi.Impact.Atlas.Reinforced.work
#print axioms Kasumi.Impact.Atlas.Reinforced.heats
#print axioms Kasumi.Impact.Atlas.Reinforced.mismatch
#print axioms Kasumi.Impact.Atlas.Reinforced.budget
#print axioms Kasumi.Impact.Atlas.Reinforced.measurable
