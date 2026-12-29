import ImpactPopulationRaw
import ImpactPopulationMonotone
import ImpactPopulationFreeze

/-! Assemble the lower envelope directly on the observable partition. No unobserved caloric values and no reference shock in the selected population. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

def knownFaces (C : Face I → I → Site) (J : Loads I) (e : Face I) (i : I) :=
  kept (J e i) (C e i)

def offset (C : Face I → I → Site) (K : Face I → I → ℝ)
    (U : Plane → ℝ) (e : Face I) :=
  ∑ i, direct e.g (point e) (e.l.phase i) (e.r.phase i) (C e i) (K e i) U

def discounted (E : Experiment I) (H : Plane → ℝ) (s : Sensor E) :=
  surface E.p (offset E.C (knownFaces E.C E.J) H) s.φ

theorem known_unchanged (G : Plane → ℝ) :
    knownFaces E.C (loads E G) = knownFaces E.C E.J := by
  funext e i
  exact kept_agrees _ _ _

theorem discounted_eq (s : Sensor E) (H : Plane → ℝ) : discounted E H s = shock E H s.φ := by
  change surface E.p _ _ = surface E.p (front (loads E H)) _
  refine agree_surface (edges_mono E.physical ?_) s.scope
  exact fun _ he => Finset.sum_congr rfl fun i _ => direct_eq (he i) H

theorem determined (s : Sensor E) (hg : observable E G) :
    0 ≤ discounted E (ceiling E.S E.F) s ∧
    discounted E (ceiling E.S E.F) s ≤ shock E G s.φ := by
  rw [discounted_eq]
  let U := ceiling E.S E.F
  let K := front (loads E U)
  have hg' := (governing hg.1).2.2.2
  have hn : OnEdges (fun e => 0 ≤ K e ∧ K e ≤ front (loads E G) e) E.p E.A := by
    apply edges_mono (edges_and E.physical hg')
    intro e he
    have ht (i) : 0 ≤ (loads E U e i).shock ∧
        (loads E U e i).shock ≤ (loads E G e i).shock := by
      have hr := direct_pos (he.2 i)
      have hk : kept (loads E G e i) (E.C e i) = kept (E.J e i) (E.C e i) :=
        kept_agrees _ _ _
      rw [common_ceiling hg.1,hk,direct_eq (he.1 i)] at hr
      exact hr
    exact ⟨Finset.sum_nonneg fun i _ => (ht i).1,Finset.sum_le_sum fun i _ => (ht i).2⟩
  exact ⟨surface_pos (F := K) (edges_mono hn (fun _ he => he.1)) s.scope s.pos,
    surface_le (is_charged s (base_correction s)) (is_charged s (hg.2 s))
      (edges_mono hn (fun _ he => he.2)) s.scope s.pos⟩

theorem ceiling_ok (E : Experiment I) : extension_ok E (ceiling E.S E.F) :=
  ⟨fun _ h => ceiling_eq (fun x hx => (E.energy x hx).1) h.1 h.2,base_correction⟩

def predicted (s : Gauge E) :=
  discounted E (ceiling E.S E.F) (s true) - discounted E (ceiling E.S E.F) (s false)

theorem predicted_eq (s : Gauge E) : predicted s = display s (ceiling E.S E.F) := by
  rw [predicted,display,discounted_eq,discounted_eq]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.known_unchanged
#print axioms Kasumi.Impact.Atlas.Calorimetry.discounted_eq
#print axioms Kasumi.Impact.Atlas.Calorimetry.determined
#print axioms Kasumi.Impact.Atlas.Calorimetry.ceiling_ok
#print axioms Kasumi.Impact.Atlas.Calorimetry.predicted_eq
