import ImpactPopulationAllocation

/-! Each reading may choose a new signed window or an entire local germ. The protocol need not have a fixed maximum depth. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

abbrev Gauge (E : Experiment I) := Bool → Sensor E

def display (s : Gauge E) (G : Plane → ℝ) :=
  shock E G (s true).φ - shock E G (s false).φ

abbrev GermAt (x : Plane) := Filter.Germ (𝓝 x) ℝ
abbrev Answer := ℝ ⊕ (Σ x, GermAt x)

inductive Protocol (E : Experiment I) where
  | stop
  | measure (s : Gauge E) (next : ℝ → Protocol E)
  | inspect (x : Plane) (next : GermAt x → Protocol E)

def logbook : Protocol E → (Plane → ℝ) → List Answer
  | .stop, _ => []
  | .measure s n, G => Sum.inl (display s G) :: logbook (n (display s G)) G
  | .inspect x n, G => Sum.inr ⟨x,G⟩ :: logbook (n G) G

def windows : Protocol E → List (Gauge E)
  | .stop => []
  | .measure s n => s :: windows (n (display s E.F))
  | .inspect _ n => windows (n E.F)

def probes : Protocol E → List Plane
  | .stop => []
  | .measure s n => probes (n (display s E.F))
  | .inspect x n => x :: probes (n E.F)

theorem replies_match (P : Protocol E) (G : Plane → ℝ) :
    logbook P G = logbook P E.F ↔
      (∀ s ∈ windows P, display s G = display s E.F) ∧
      ∀ x ∈ probes P, G =ᶠ[𝓝 x] E.F := by
  induction P with
  | stop => simp [logbook,windows,probes]
  | measure s n ih =>
    rw [logbook, logbook, List.cons.injEq, Sum.inl.injEq, windows, probes]
    by_cases he : display s G = display s E.F
    · rw [he,ih]
      simp [he]
    · simp [he]
  | inspect x n ih =>
    rw [logbook, logbook, List.cons.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, windows, probes]
    by_cases he : (G : GermAt x) = E.F
    · rw [he,ih]
      simp [Filter.Germ.coe_eq.mp he]
    · simp [Filter.Germ.coe_eq.not.mp he]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.replies_match
