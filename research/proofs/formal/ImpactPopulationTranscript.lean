import ImpactPopulationGuarantee

/-! The actual transcript determines every scalar recorded on the realised path. A repeated sensor consumes a fresh entry in the correlated noise vector. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

open Kasumi.Impact.Price (charge peak exactOn fee_nonneg)
variable {N : Type} [Fintype N]

variable (B : (N → ℝ) →ₗ[ℝ] Index P → ℝ) (z : (N → ℝ) →ₗ[ℝ] ℝ)

theorem forced_path (e : ℕ → ℝ) (h : noisy P G e = logbook P E.F) :
    (∀ i : Index P, instruments P G i + e i.val = instruments P E.F i) ∧
    (∀ x ∈ probes P, G =ᶠ[𝓝 x] E.F) := by
  induction P generalizing e with
  | stop =>
    constructor
    · intro i
      exact Fin.elim0 i
    simp [probes]
  | measure u n ih =>
    rw [noisy,logbook,List.cons.injEq,Sum.inl.injEq] at h
    obtain ⟨he,hr⟩ := h
    rw [he] at hr
    obtain ⟨hi,hp⟩ := ih _ _ hr
    refine ⟨?_,hp⟩
    intro i
    cases i using Fin.cases
    · exact he
    next i => exact hi i
  | inspect x n ih =>
    rw [noisy,logbook,List.cons.injEq,Sum.inr.injEq,Sigma.mk.injEq,heq_eq_eq] at h
    obtain ⟨⟨_,he⟩,hr⟩ := h
    rw [he] at hr
    obtain ⟨hi,hp⟩ := ih _ e hr
    refine ⟨hi,?_⟩
    rw [probes]
    exact List.forall_mem_cons.mpr ⟨Filter.Germ.coe_eq.mp he,hp⟩

omit [Fintype N] in
theorem record_iff (G : Plane → ℝ) (e : N → ℝ) :
    recording P B G e = logbook P E.F ↔
    readout P B G e = instruments P E.F ∧
      ∀ x ∈ probes P, G =ᶠ[𝓝 x] E.F := by
  constructor
  · intro h
    obtain ⟨hi,hp⟩ := forced_path P _ h
    simp only [stream_index] at hi
    exact ⟨funext hi,hp⟩
  rintro ⟨hi,hp⟩
  apply same_path P _ _ _ hp
  intro i
  rw [stream_index]
  exact congrFun hi i

def feasible (ε : ℝ) :=
  {t | ∃ G e, observable E G ∧ ‖e‖ ≤ ε ∧ recording P B G e = logbook P E.F ∧ wanted s z G e = t}

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.forced_path
#print axioms Kasumi.Impact.Atlas.Calorimetry.record_iff
