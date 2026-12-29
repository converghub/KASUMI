import ImpactMovingFrame

/-! Transport of the coupled laws, including the rank-one compatibility
on every active crossing. Reversing the frame restores the complete law
on the original observation set. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set

variable (c : Vec) {I : Type} {p : Flow.Mesh I} {J : Flow.Loads I} {A : Set X}

theorem tags {e : Flow.Face I} (he : e.g.n ≠ 0) (h : Flow.Tags e) :
    Flow.Tags (edge c e) := by
  intro i
  exact same_material c he (x := point (edge c e)) (by rw [edge_point c he]; exact h i)

theorem contacts {e : Flow.Face I} (he : e.g.n ≠ 0) (h : Flow.Contacts J e) :
    Flow.Contacts (loads c J) (edge c e) := by
  refine ⟨tags c he h.1,fun i => ?_⟩
  rw [loads_edge]
  have heq := edge_point c he
  refine ⟨joint c he (x := point (edge c e)) ?_,compatible c he (x := point (edge c e)) ?_⟩
  · rw [heq]
    exact (h.2 i).1
  rw [heq]
  exact (h.2 i).2

theorem tags_mesh (hp : Spatial p) (h : OnEdges Flow.Tags p A) :
    OnEdges Flow.Tags (mesh c p) (pull c ⁻¹' A) :=
  edges_mesh c hp h fun _ => tags c

theorem admissible_mesh (hp : Spatial p) (h : OnBulk Flow.Admissible p A) :
    OnBulk Flow.Admissible (mesh c p) (pull c ⁻¹' A) :=
  bulk_mesh c hp h fun _ _ => admissible c

variable [Fintype I]

theorem coupled (hp : Spatial p) (h : Flow.CoupledLaw p J A) :
    Flow.CoupledLaw (mesh c p) (loads c J) (pull c ⁻¹' A) :=
  ⟨bulk_mesh c hp h.1 fun _ _ => interior c,
    edges_mesh c hp h.2 fun _ => contacts c⟩

theorem coupled_iff (hp : Spatial p) :
    Flow.CoupledLaw (mesh c p) (loads c J) (pull c ⁻¹' A) ↔ Flow.CoupledLaw p J A := by
  refine ⟨fun h => ?_,coupled c hp⟩
  simpa only [mesh_cancel,loads_cancel,preimage_cancel] using
    coupled (-c) (spatial_mesh c hp) h

theorem distribution (hp : Spatial p) (hc : Flow.SmoothFlux p)
    (h : Flow.CoupledLaw p J A) :
    Flow.Distribution (mesh c p) (loads c J) (pull c ⁻¹' A) :=
  Flow.distributional (smooth_mesh c hc) (coupled c hp h)

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.tags
#print axioms Kasumi.Impact.Atlas.Boost.contacts
#print axioms Kasumi.Impact.Atlas.Boost.tags_mesh
#print axioms Kasumi.Impact.Atlas.Boost.admissible_mesh
#print axioms Kasumi.Impact.Atlas.Boost.coupled
#print axioms Kasumi.Impact.Atlas.Boost.coupled_iff
#print axioms Kasumi.Impact.Atlas.Boost.distribution
