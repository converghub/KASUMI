import ImpactPopulationDecoder

/-! Finite adaptive measurements with a signed error sequence. Each scalar reading consumes one entry. Germ inspections are exact. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

def noisy : Protocol E → (Plane → ℝ) → (ℕ → ℝ) → List Answer
  | .stop, _, _ => []
  | .measure s n, G, e =>
    Sum.inl (display s G + e 0) :: noisy (n (display s G + e 0)) G (fun k => e (k+1))
  | .inspect x n, G, e => Sum.inr ⟨x,G⟩ :: noisy (n G) G e

variable (P : Protocol E)

theorem quiet (G : Plane → ℝ) : noisy P G 0 = logbook P G := by
  induction P with
  | stop => rfl
  | measure s n ih =>
    rw [noisy,Pi.zero_apply,add_zero,logbook]
    exact congrArg _ (ih _)
  | inspect x n ih => rw [noisy,logbook,ih]

theorem same_path (G : Plane → ℝ) (e : ℕ → ℝ)
    (hi : ∀ i : Index P, instruments P G i + e i.val = instruments P E.F i)
    (hp : ∀ x ∈ probes P, G =ᶠ[𝓝 x] E.F) : noisy P G e = logbook P E.F := by
  induction P generalizing e with
  | stop => rfl
  | measure s n ih =>
    rw [noisy,logbook]
    have hz : display s G + e 0 = display s E.F :=
      hi ⟨0,by simp [windows]⟩
    rw [hz]
    refine congrArg _ (ih _ _ ?_ hp)
    exact fun i => hi (Fin.succ i)
  | inspect x n ih =>
    rw [noisy,logbook]
    have hx := hp x (by simp [probes])
    have ht : (G : GermAt x) = (E.F : GermAt x) := Quotient.sound hx
    rw [ht]
    exact congrArg _ (ih _ e hi (fun y hy => hp y (by simp [probes,hy])))

def stream (v : Index P → ℝ) (n : ℕ) :=
  if h : n < (windows P).length then v ⟨n,h⟩ else 0

theorem stream_index (v : Index P → ℝ) (i : Index P) : stream P v i.val = v i := by
  simp only [stream,dif_pos i.isLt]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.quiet
#print axioms Kasumi.Impact.Atlas.Calorimetry.same_path
#print axioms Kasumi.Impact.Atlas.Calorimetry.stream_index
