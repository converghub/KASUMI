import ImpactAtlasSystem

/-! Necessity recovers the conservation jumps and Hadamard compatibility,
without inferring material parameters or constitutive admissibility. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {I : Type} [Fintype I] {p : Mesh I} {J : Loads I} {A : Set X}

structure RegularData (p : Mesh I) (J : Loads I) : Prop where
  fluxes : SmoothFlux p
  bulk : ∀ i q, Every (fun m => Nice (source i q m)) p
  faces : ∀ i q, RegularFaces (rhs J i q) p

theorem system_iff (ha : IsOpen A) (hc : RegularData p J)
    (hb : OnBulk Admissible p A) (ht : OnEdges Tags p A) :
    Distribution p J A ↔ Local p J A := by
  have w (i : I) (q : Qty) := weak_iff ha (hc.fluxes i q) (hc.bulk i q) (hc.faces i q)
  constructor
  · intro h
    have e (i : I) (q : Qty) := (w i q).mp (h i q)
    constructor
    · have he : ∀ᵐ x ∂volume, ∀ i q, x ∈ A →
          density (flux i q) (select p x) x = source i q (select p x) x :=
        ae_all_iff.mpr fun i => ae_all_iff.mpr fun q => (e i q).1
      filter_upwards [hb,he] with x hx he' hA
      exact (interior_iff (hx hA)).mp fun i q => he' i q hA
    have he : OnEdges (fun a => ∀ i q, jump (flux i q) a = rhs J i q a) p A :=
      edges_all fun i => edges_all fun q => (e i q).2
    exact edges_mono (edges_and ht he) fun _ h => (matching_iff h.1 _).mp h.2
  exact fun h i q => (w i q).mpr (phase_data h ht i q)

def residual (p : Mesh I) (J : Loads I) (i : I) (q : Qty) :=
  Atlas.defect p (flux i q) (source i q) (rhs J i q)
def bound (p : Mesh I) (J : Loads I) (i : I) (q : Qty) :=
  certificate p (flux i q) (source i q) (rhs J i q)

theorem bound_sharp (hc : RegularData p J) {φ : Scalar} (hp : Test φ) (hn : 0 ≤ φ)
    (i : I) (q : Qty) :
    IsLUB {r | ∃ ψ, Probe φ ψ ∧ r = |residual p J i q ψ|} (bound p J i q φ) :=
  sharp (hc.fluxes i q) (hc.bulk i q) (hc.faces i q) hp hn

theorem residual_bound (hc : RegularData p J) {φ ψ : Scalar} (hp : Test φ) (hq : Probe φ ψ)
    (i : I) (q : Qty) :
    |residual p J i q ψ| ≤ bound p J i q φ :=
  certified (hc.fluxes i q) (hc.bulk i q) (hc.faces i q) hp hq

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.system_iff
#print axioms Kasumi.Impact.Atlas.Flow.bound_sharp
#print axioms Kasumi.Impact.Atlas.Flow.residual_bound
