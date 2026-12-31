import ImpactPopulationDifference
import ImpactPopulationDiffuse

/-! Separate the finite atomic part inspected along the baseline branch. Repeated probes are counted once. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

open scoped Classical

def unseenStates (E : Experiment I) := Observation.hidden positive E.S
def unresolved (P : Protocol E) := Observation.hidden positive (coverage P)
def sites (P : Protocol E) := (probes P).toFinset.filter (fun x => x ∈ unseenStates E)

theorem site_iff {x : Plane} : x ∈ sites P ↔ x ∈ probes P ∧ x ∈ unseenStates E := by
  simp [sites]

theorem partition :
    Disjoint (unresolved P) (sites P : Set Plane) ∧
    unresolved P ∪ (sites P : Set Plane) = unseenStates E := by
  rw [unresolved,coverage_gap]
  constructor
  · exact disjoint_left.mpr (fun _ hu hs => hu.2 ((site_iff P).mp hs).1)
  · ext x
    change (x ∈ unseenStates E ∧ x ∉ probes P) ∨ x ∈ sites P ↔ x ∈ unseenStates E
    rw [site_iff]
    tauto

def atom (x : Plane) (i : Column P) := (panel P s i).real {x}

theorem integrate_sites {K : Plane → ℝ} (hi : ∀ i, IntegrableOn K positive (panel P s i)) :
    Observation.change (panel P s) (unseenStates E) K =
    Observation.change (panel P s) (unresolved P) K +
    ∑ x ∈ sites P, K x • atom P s x := by
  obtain ⟨hd,he⟩ := partition P
  ext i
  have ht : IntegrableOn K (unseenStates E) (panel P s i) := (hi i).mono_set fun _ h => h.1
  rw [←he] at ht
  have hu := ht.mono_set subset_union_right
  rw [Observation.change,←he,moment,setIntegral_union hd (sites P).measurableSet
      (ht.mono_set subset_union_left) hu,integral_finset _ _ hu]
  simp only [Observation.change,moment,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,atom,mul_comm]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.site_iff
#print axioms Kasumi.Impact.Atlas.Calorimetry.partition
#print axioms Kasumi.Impact.Atlas.Calorimetry.integrate_sites
