import ImpactAtlasFive
import ImpactAtlasZero

/-! Sharp signed caloric residual of an arbitrary reconstruction. Neither
exact balance nor interface admissibility is assumed in the estimate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {I : Type} [Fintype I]

def mismatch (p : Mesh I) (J : Loads I) (ψ : Scalar) :=
  observed p ψ - work p J ψ - ∑ i, heats p J ψ i

def budget (p : Mesh I) (J : Loads I) :=
  certificate p current volumeHeat (faceHeat J)

variable {p : Mesh I} {J : Loads I} {φ ψ : Scalar} {A : Set X}

theorem mismatch_eq (hm : MeasurableHeat p J) (hp : Test ψ) :
    mismatch p J ψ = -Atlas.defect p current volumeHeat (faceHeat J) ψ := by
  rw [mismatch,observed,Atlas.defect,five_terms hm (nice hp.smooth.continuous) hp.cpt]
  ring

theorem estimate (hc : SmoothFlux p) (hm : MeasurableHeat p J)
    (hp : Test φ) (hq : Probe φ ψ) : |mismatch p J ψ| ≤ budget p J φ := by
  rw [mismatch_eq hm hq.1,abs_neg]
  exact certified (smooth_heat hc) (volume_regular hm) (face_regular hm) hp hq

theorem optimal (hc : SmoothFlux p) (hm : MeasurableHeat p J)
    (hp : Test φ) (hn : 0 ≤ φ) :
    IsLUB {r | ∃ ψ, Probe φ ψ ∧ r = |mismatch p J ψ|} (budget p J φ) := by
  refine ⟨?_,fun b hb => ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact estimate hc hm hp hv
  apply (sharp (smooth_heat hc) (volume_regular hm) (face_regular hm) hp hn).2
  rintro _ ⟨v,hv,rfl⟩
  exact hb ⟨v,hv,by rw [mismatch_eq hm hv.1,abs_neg]⟩

theorem vanishes (ha : IsOpen A) (hc : SmoothFlux p) (hm : MeasurableHeat p J) :
    (∀ φ, Test φ → 0 ≤ φ → tsupport φ ⊆ A → budget p J φ = 0) ↔
    (OnBulk (fun m x => divergence (current m) x = volumeHeat m x) p A ∧
      OnEdges (fun e => jump current e = faceHeat J e) p A) :=
  (zero_iff ha (smooth_heat hc) (volume_regular hm) (face_regular hm)).trans
    (weak_iff ha (smooth_heat hc) (volume_regular hm) (face_regular hm))

theorem zero_all (ha : IsOpen A) (hc : RegularData p J)
    (hb : OnBulk Admissible p A) (ht : OnEdges Tags p A) :
    (∀ i q φ, Test φ → 0 ≤ φ → tsupport φ ⊆ A → bound p J i q φ = 0) ↔
      Local p J A := by
  rw [←system_iff ha hc hb ht]
  exact forall_congr' fun i => forall_congr' fun q =>
    zero_iff ha (hc.fluxes i q) (hc.bulk i q) (hc.faces i q)

theorem thermal_work {m : State I} {x : X} (h : Admissible m x) :
    divergence (current m) x - volumeHeat m x =
      ∑ i, Coupled.defect (m.phase i) x (resistance m x i) (energySource m x i) := by
  have eq (i : I) : divergence (thermal (m.phase i)) x =
      reversible (m.phase i) x + PhaseDrag.heat (velocities m x) (m.resistance x) i +
      (if (m.phase i).solid = false then viscosity (m.phase i) x else 0) +
      (if (m.phase i).solid = true then viscosity (m.phase i) x else 0) -
      PhaseDrag.lap (m.exchange x) (fun j => (m.phase j).θ x) i +
      Coupled.defect (m.phase i) x (resistance m x i) (energySource m x i) := by
    rw [Coupled.residual (h.material i).toRegular (resistance m x i) (energySource m x i),
      PhaseDrag.local_power]
    unfold dot energySource resistance velocities
    simp only [mul_comm (PhaseDrag.force _ _ _ _)]
    cases (m.phase i).solid <;> simp <;> ring
  have d (k : Slot) :
      dx k (current m k) x = ∑ i, dx k (thermal (m.phase i) k) x :=
    dx_sum _ (fun i => (h.material i).u k) _
  simp only [divergence,d]
  rw [Finset.sum_comm]
  change (∑ i, divergence (thermal (m.phase i)) x) - _ = _
  simp only [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    PhaseDrag.balanced_force h.exchange.1,sub_zero,volumeHeat,compression,drag,fluid,solid,loss]
  ring

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.mismatch_eq
#print axioms Kasumi.Impact.Atlas.Flow.estimate
#print axioms Kasumi.Impact.Atlas.Flow.optimal
#print axioms Kasumi.Impact.Atlas.Flow.vanishes
#print axioms Kasumi.Impact.Atlas.Flow.zero_all
#print axioms Kasumi.Impact.Atlas.Flow.thermal_work
