import ImpactMovingHeat
import ImpactAtlasEstimate

/-! The signed discrepancy and its sharp envelope are invariant even
for a reconstruction failing the equations. A regular current suffices
for the density transformation. No jump law is used. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set

variable (c : Vec) {I : Type} [Fintype I] {p : Flow.Mesh I}

theorem mismatch_mesh (hp : Spatial p) (J : Flow.Loads I) (φ : Scalar) :
    Flow.mismatch (mesh c p) (loads c J) (φ ∘ pull c) = Flow.mismatch p J φ := by
  simp only [Flow.mismatch,observed_mesh c hp,work_mesh c hp,heats_mesh c hp]

theorem budget_mesh (hp : Spatial p) (hc : Flow.SmoothFlux p) (J : Flow.Loads I)
    (φ : Scalar) : Flow.budget (mesh c p) (loads c J) (φ ∘ pull c) = Flow.budget p J φ := by
  unfold Flow.budget certificate variation
  refine account_mesh c hp (every_mono (Flow.smooth_heat hc) ?_) ?_ φ
  · intro m hm x
    simp only [Pi.sub_apply,volumeHeat_state,density,current_state]
    rw [divergence_carry c (fun k => (hm k).differentiable le_rfl _)]
  intro e he
  simp only [Pi.sub_apply,faceHeat_edge,jump_edge c (current_state c) he]

theorem budget (hp : Spatial p) (hc : Flow.SmoothFlux p) (J : Flow.Loads I)
    (φ : Scalar) : Flow.budget (mesh c p) (loads c J) φ = Flow.budget p J (φ ∘ pull (-c)) := by
  rw [←budget_mesh c hp hc,probe_cancel]

theorem optimum (hp : Spatial p) (hc : Flow.SmoothFlux p) {J : Flow.Loads I}
    (hm : Flow.MeasurableHeat p J) {φ : Scalar} (ht : Test φ) (hn : 0 ≤ φ) :
    IsLUB {r | ∃ ψ, Probe (φ ∘ pull c) ψ ∧ r = |Flow.mismatch (mesh c p) (loads c J) ψ|}
      (Flow.budget p J φ) := by
  rw [←budget_mesh c hp hc]
  exact Flow.optimal (smooth_mesh c hc) (measurable_heat c hp hm) (probe_test c ht)
    (fun x => hn (pull c x))

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.mismatch_mesh
#print axioms Kasumi.Impact.Atlas.Boost.budget_mesh
#print axioms Kasumi.Impact.Atlas.Boost.budget
#print axioms Kasumi.Impact.Atlas.Boost.optimum
