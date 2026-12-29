import ImpactMovingJump
import ImpactMovingDecode

/-! The reconstructed mechanical load has an extra contribution
proportional to the mass imbalance. For a nonzero boost, covariance
of the full decoded load is equivalent to continuity of mass flux.
The caloric outputs are independent of this condition. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Resolved Finset

def corrected (c : Vec) (u : Flow.Rates) (d : ℝ) : Flow.Rates :=
  ⟨u.work,u.shock,u.slip,fun j => u.force j + c j * d,
    u.power + dot c c / 2 * d + dot u.force c⟩

variable (c : Vec) {g : Graph} (M : Model) (l r : Body) (x : X)

theorem recover_graph (hg : g.n ≠ 0) :
    recover M (graph c g) x (body c l) (body c r) =
      corrected c (recover M g (pull c x) l r) (Flow.transfer g (pull c x) l r .mass) := by
  simp only [recover,corrected,trace_shock c l r x hg,trace_slip c l r x hg,
    transfer_mix c _ hg,mix,dot,
    mul_comm (c _) (Flow.transfer g (pull c x) l r (.impulse _))]

theorem corrected_iff (u : Flow.Rates) (d : ℝ) :
    corrected c u d = rates c u ↔ c = 0 ∨ d = 0 := by
  constructor
  · intro h
    by_cases hd : d = 0
    · exact .inr hd
    left
    funext j
    have he := congrFun (congrArg Flow.Rates.force h) j
    simp only [corrected,rates,add_eq_left,mul_eq_zero,hd,or_false] at he
    exact he
  rintro (hc|hd)
  · simp [corrected,rates,hc,dot]
  simp [corrected,rates,hd]

theorem recover_iff (hg : g.n ≠ 0) :
    recover M (graph c g) x (body c l) (body c r) = rates c (recover M g (pull c x) l r) ↔
    c = 0 ∨ Flow.carrier g (pull c x) r = Flow.carrier g (pull c x) l := by
  rw [recover_graph c M l r x hg,corrected_iff,Flow.transfer,sub_eq_zero]
  rfl

variable {I : Type} (N : I → Model) {e : Flow.Face I} {p : Flow.Mesh I} {A : Set X}

def MassContinuous (e : Flow.Face I) :=
  ∀ i, Flow.carrier e.g (point e) (e.r.phase i) = Flow.carrier e.g (point e) (e.l.phase i)

theorem decode_iff (he : e.g.n ≠ 0) (hc : c ≠ 0) :
    decode N (edge c e) = loads c (decode N) (edge c e) ↔ MassContinuous e := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  have h := recover_iff c (N i) (e.l.phase i) (e.r.phase i) (point (edge c e)) he
  rw [edge_point c he,or_iff_right hc] at h
  rw [loads_edge]
  exact h

theorem decode_mesh_iff (hp : Spatial p) (hc : c ≠ 0) :
    OnEdges (fun e => decode N e = loads c (decode N) e) (mesh c p) (pull c ⁻¹' A) ↔
      OnEdges MassContinuous p A := by
  constructor
  · intro h
    have hh : OnEdges MassContinuous (mesh (-c) (mesh c p)) (pull (-c) ⁻¹' (pull c ⁻¹' A)) := by
      refine edges_mesh (-c) (spatial_mesh c hp) h ?_
      intro e he hd
      apply (decode_iff c N (e := edge (-c) e) he hc).mp
      rwa [edge_add,neg_add_cancel,edge_zero]
    rwa [mesh_cancel,preimage_cancel] at hh
  intro h
  exact edges_mesh c hp h fun _ he => (decode_iff c N he hc).mpr

theorem decode_covariant (hp : Spatial p) (h : OnEdges MassContinuous p A) :
    OnEdges (fun e => decode N e = loads c (decode N) e) (mesh c p) (pull c ⁻¹' A) := by
  by_cases hc : c = 0
  · rw [hc,loads_zero]
    exact edges_mesh 0 hp h fun _ _ _ => rfl
  exact (decode_mesh_iff c N hp hc).mpr h

theorem decode_coupled [Fintype I] (hp : Spatial p) {J : Flow.Loads I}
    (h : Flow.CoupledLaw p J A) :
    OnEdges (fun e => decode N e = loads c (decode N) e) (mesh c p) (pull c ⁻¹' A) :=
  decode_covariant c N hp (edges_mono h.2 fun _ he i =>
    (Flow.joint_transfer (he.2 i).1).1.mass)

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.recover_graph
#print axioms Kasumi.Impact.Atlas.Boost.corrected_iff
#print axioms Kasumi.Impact.Atlas.Boost.recover_iff
#print axioms Kasumi.Impact.Atlas.Boost.decode_iff
#print axioms Kasumi.Impact.Atlas.Boost.decode_mesh_iff
#print axioms Kasumi.Impact.Atlas.Boost.decode_covariant
#print axioms Kasumi.Impact.Atlas.Boost.decode_coupled
