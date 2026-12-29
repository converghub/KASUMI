import ImpactMovingEOS

/-! The three caloric outputs of the trace decoder are covariant on
every sheet, even before the traces satisfy an equation. This also
transports decoded readings for arbitrary weights on the entire mesh. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Resolved MeasureTheory Set

variable (c : Vec) {g : Graph} (l r : Body) (x : X)

theorem gas_shock (d : GasDatum) (m : ℝ) :
    gasShock d (body c l) (body c r) x m = gasShock d l r (pull c x) m := by
  cases d <;> rfl

theorem solid_shock (u : Interface.Caloric) (m : ℝ) :
    solidShock u (body c l) (body c r) x m = solidShock u l r (pull c x) m := rfl

theorem trace_shock (hg : g.n ≠ 0) (M : Model) :
    traceShock M (graph c g) x (body c l) (body c r) = traceShock M g (pull c x) l r := by
  simp only [traceShock,carrier c hg,gas_shock,solid_shock,show (body c l).solid = l.solid from rfl]

theorem transfer_heat (hg : g.n ≠ 0) :
    Flow.transfer (graph c g) x (body c l) (body c r) .caloric =
      Flow.transfer g (pull c x) l r .caloric := by
  simp only [Flow.transfer,Flow.row,thermal_body,through_carry c hg]

theorem trace_slip (hg : g.n ≠ 0) :
    traceSlip (graph c g) x (body c l) (body c r) = traceSlip g (pull c x) l r := by
  simp only [traceSlip,carrier c hg,transfer_heat c l r x hg]

variable {I : Type} (M : I → Model) {e : Flow.Face I}

theorem decode_edge (he : e.g.n ≠ 0) (i : I) :
    (decode M (edge c e) i).work = (decode M e i).work ∧
    (decode M (edge c e) i).shock = (decode M e i).shock ∧
    (decode M (edge c e) i).slip = (decode M e i).slip := by
  have hg : (edge c e).g = graph c e.g := rfl
  have hl : (edge c e).l.phase i = body c (e.l.phase i) := rfl
  have hr : (edge c e).r.phase i = body c (e.r.phase i) := rfl
  simp only [decode,recover,hg,hl,hr,trace_shock c _ _ _ he,trace_slip c _ _ _ he,
    transfer_heat c _ _ _ he,edge_point c he,and_self]

variable [Fintype I] {p : Flow.Mesh I} {A : Set X}

theorem decoded_heats (hp : Spatial p) (φ : Scalar) :
    Flow.heats (mesh c p) (decode M) (φ ∘ pull c) = Flow.heats p (decode M) φ := by
  have hf (e : Flow.Face I) (he : e.g.n ≠ 0) :
      Flow.front (decode M) (edge c e) = Flow.front (decode M) e :=
    Finset.sum_congr rfl fun i _ => (decode_edge c M he i).2.1
  have hs (e : Flow.Face I) (he : e.g.n ≠ 0) :
      Flow.sliding (decode M) (edge c e) = Flow.sliding (decode M) e :=
    Finset.sum_congr rfl fun i _ => (decode_edge c M he i).2.2
  rw [Flow.heats,component_mesh c hp (fun x m => drag_state c x m),
    component_mesh c hp (fun x m => fluid_state c x m),
    component_mesh c hp (fun x m => solid_state c x m),surface_mesh c hp hf,surface_mesh c hp hs]
  rfl

theorem decoded_work (hp : Spatial p) (φ : Scalar) :
    Flow.work (mesh c p) (decode M) (φ ∘ pull c) = Flow.work p (decode M) φ := by
  have hw (e : Flow.Face I) (he : e.g.n ≠ 0) :
      Flow.pressure (decode M) (edge c e) = Flow.pressure (decode M) e :=
    Finset.sum_congr rfl fun i _ => (decode_edge c M he i).1
  rw [Flow.work,component_mesh c hp (fun x m => compression_state c x m),surface_mesh c hp hw]
  rfl

theorem decoded_readings (hp : Spatial p) (φ : Scalar) :
    Flow.heats (mesh c p) (decode M) φ = Flow.heats p (decode M) (φ ∘ pull (-c)) ∧
    Flow.work (mesh c p) (decode M) φ = Flow.work p (decode M) (φ ∘ pull (-c)) := by
  rw [←decoded_heats c M hp,←decoded_work c M hp,probe_cancel]
  exact ⟨rfl,rfl⟩

variable {M}

theorem decoded_balance (hp : Spatial p) (h : RegularField M p A) (hc : Flow.SmoothFlux p)
    {φ : Scalar} (ht : Test φ) (hs : Function.support φ ⊆ pull c ⁻¹' A) :
    IntegrableReadings (mesh c p) (decode M) φ ∧
    Flow.observed (mesh c p) φ - Flow.work p (decode M) (φ ∘ pull (-c)) =
      ∑ i, Flow.heats p (decode M) (φ ∘ pull (-c)) i := by
  obtain ⟨he,hw⟩ := decoded_readings c M hp φ
  rw [←he,←hw]
  exact probe_balance (regular_field c hp h) (smooth_mesh c hc) ht hs

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.gas_shock
#print axioms Kasumi.Impact.Atlas.Boost.solid_shock
#print axioms Kasumi.Impact.Atlas.Boost.trace_shock
#print axioms Kasumi.Impact.Atlas.Boost.transfer_heat
#print axioms Kasumi.Impact.Atlas.Boost.trace_slip
#print axioms Kasumi.Impact.Atlas.Boost.decode_edge
#print axioms Kasumi.Impact.Atlas.Boost.decoded_heats
#print axioms Kasumi.Impact.Atlas.Boost.decoded_work
#print axioms Kasumi.Impact.Atlas.Boost.decoded_readings
#print axioms Kasumi.Impact.Atlas.Boost.decoded_balance
