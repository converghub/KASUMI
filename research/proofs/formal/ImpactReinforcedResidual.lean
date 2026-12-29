import ImpactReinforcedMesh

/-! All eighteen equations propagate unchanged. In fact, both their
signed weak residuals and their sharp variation certificates agree even
on a history that fails the equations. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

variable {I : Type} {S : Material} {p : Flow.Mesh I} {J J' : Flow.Loads I} {A : Set X}

theorem jump_eq {C C' : Flow.State I → Current} (hc : ∀ m, Fits S m → C' (state S m) = C m)
    (e : Flow.Face I) (hl : Fits S e.l) (hr : Fits S e.r) :
    jump C' (edge S e) = jump C e := by
  delta jump normal
  simp only [edge,hc _ hl,hc _ hr]
  rfl

theorem certificate_eq {C C' : Flow.State I → Current} {V V' : Flow.State I → Scalar}
    {F F' : Flow.Face I → ℝ} (hp : Every (Fits S) p)
    (hc : ∀ m, Fits S m → C' (state S m) = C m)
    (hv : ∀ m, Fits S m → V' (state S m) = V m)
    (hf : ∀ e, F' (edge S e) = F e) :
    certificate (mesh S p) C' V' F' = certificate p C V F := by
  unfold certificate variation
  apply account_eq hp
  · intro m hm
    delta density
    simp only [Pi.sub_apply,hc m hm,hv m hm]
  intro e hl hr
  simp only [Pi.sub_apply,hf,jump_eq hc e hl hr]

theorem fluxes (hp : Every (Fits S) p) (i : I) (q : Flow.Qty) :
    readout (mesh S p) (Flow.flux i q) = readout p (Flow.flux i q) :=
  readout_eq hp (fun _ hm => flux_eq hm i q)

variable [Fintype I]

theorem accounts (hp : Every (Fits S) p) (hj : Preserves S J J') (i : I) (q : Flow.Qty) :
    account (Flow.source i q) (Flow.rhs J' i q) (mesh S p) =
      account (Flow.source i q) (Flow.rhs J i q) p :=
  account_eq hp (fun m _ => source_eq S m i q) (fun e _ _ => rhs_eq hj i q e)

theorem residuals (hp : Every (Fits S) p) (hj : Preserves S J J') (i : I) (q : Flow.Qty) :
    Flow.residual (mesh S p) J' i q = Flow.residual p J i q := by
  funext ψ
  delta Flow.residual
  rw [Atlas.defect,fluxes hp,accounts hp hj]
  rfl

theorem bounds (hp : Every (Fits S) p) (hj : Preserves S J J') (i : I) (q : Flow.Qty) :
    Flow.bound (mesh S p) J' i q = Flow.bound p J i q :=
  certificate_eq hp (fun _ hm => flux_eq hm i q) (fun m _ => source_eq S m i q)
    (rhs_eq hj i q)

theorem distribution_iff (hp : Every (Fits S) p) (hj : Preserves S J J') :
    Flow.Distribution (mesh S p) J' A ↔ Flow.Distribution p J A := by
  simp only [Flow.Distribution,fluxes hp,accounts hp hj]

theorem regular_data (hp : Every (Fits S) p) (hj : Preserves S J J') (h : Flow.RegularData p J) :
    Flow.RegularData (mesh S p) J' := by
  refine ⟨smooth_mesh hp h.fluxes,fun i q => ?_,fun i q => faces_mesh (h.faces i q) (rhs_eq hj i q)⟩
  exact every_mesh hp (h.bulk i q) (fun m _ h₀ => by rw [source_eq S m]; exact h₀)

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.jump_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.certificate_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.fluxes
#print axioms Kasumi.Impact.Atlas.Reinforced.accounts
#print axioms Kasumi.Impact.Atlas.Reinforced.residuals
#print axioms Kasumi.Impact.Atlas.Reinforced.bounds
#print axioms Kasumi.Impact.Atlas.Reinforced.distribution_iff
#print axioms Kasumi.Impact.Atlas.Reinforced.regular_data
