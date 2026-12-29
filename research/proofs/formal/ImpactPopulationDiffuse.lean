import ImpactPopulationCriterion

/-! Finite germ inspection cannot remove any diffuse discrepancy. Possible improvements come exclusively from atoms at inspected states. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

theorem coverage_gap : Observation.hidden positive (coverage P) =
    Observation.hidden positive E.S \ {x | x ∈ probes P} := by
  rw [Observation.hidden,coverage,closure_union,(probes P).finite_toSet.isClosed.closure_eq]
  unfold Observation.hidden
  ext x
  simp only [mem_diff,mem_union,not_or]
  exact and_assoc.symm

theorem remove_null {μ : Measure Plane} (h : μ {x | x ∈ probes P} = 0) :
    μ.restrict (Observation.hidden positive (coverage P)) =
    μ.restrict (Observation.hidden positive E.S) := by
  rw [coverage_gap]
  apply Measure.restrict_congr_set
  have hn : ∀ᵐ x ∂μ, x ∉ probes P := by rw [ae_iff]; simpa using h
  filter_upwards [hn] with x hx
  exact propext ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩

theorem no_atoms (h : ∀ i, panel P s i {x | x ∈ probes P} = 0) :
    solvable P s ↔ Recovered (panel P s) (contrast P none) (matrix P)
      (Observation.hidden positive E.S) := by
  have he (w : Column P → ℝ) : halfPopulation (panel P s) w {x | x ∈ probes P} = 0 := by
    simp only [halfPopulation,Measure.finset_sum_apply,Measure.smul_apply,h,smul_zero,Finset.sum_const_zero]
  unfold solvable Recovered Observation.Balanced
  exact exists_congr fun c => by rw [remove_null P (he _),remove_null P (he _)]

theorem diffuse [∀ i, NoAtoms (panel P s i)] :
    (∀ G, observable E G → logbook P G = logbook P E.F → display s G = display s E.F) ↔
    Recovered (panel P s) (contrast P none) (matrix P)
      (Observation.hidden positive E.S) :=
  (identifiable P s).trans (no_atoms P s (fun _ => (probes P).finite_toSet.measure_zero _))

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.coverage_gap
#print axioms Kasumi.Impact.Atlas.Calorimetry.remove_null
#print axioms Kasumi.Impact.Atlas.Calorimetry.no_atoms
#print axioms Kasumi.Impact.Atlas.Calorimetry.diffuse
