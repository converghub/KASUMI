import ImpactMeasureCutoff

/-! Finite-measure observations are compared on open patches. Compact smooth tests detect every signed discrepancy. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

open MeasureTheory
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def Probe (D : Set E) (g : E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ D

omit [FiniteDimensional ℝ E] [IsFiniteMeasure ν] in
theorem integrable (hg : Probe D g) : Integrable g μ :=
  hg.1.continuous.integrable_of_hasCompactSupport hg.2.1

theorem compare (h : ∀ g, Probe D g → ∫ x, g x ∂μ ≤ ∫ x, g x ∂ν)
    (ho : IsOpen S) (hs : S ⊆ D) : μ S ≤ ν S := by
  rw [ho.measure_eq_iSup_isCompact μ]
  refine iSup_le fun C => iSup_le fun hc => iSup_le fun hC => ?_
  obtain ⟨g,hd,hg,hu,hb,he⟩ := cutoff hC ho hc
  have hp : Probe D g := ⟨hd,hg,hu.trans hs⟩
  have lb : C.indicator (1 : E → ℝ) ≤ g := by
    intro x
    by_cases hx : x ∈ C
    · simp [hx,he x hx]
    · simpa [hx] using (hb x).1
  have ub : g ≤ S.indicator (1 : E → ℝ) := by
    intro x
    by_cases hx : x ∈ S
    · simpa [hx] using (hb x).2
    · have hx' : x ∉ tsupport g := fun z => hx (hu z)
      have ez : g x = 0 := (not_mem_tsupport_iff_eventuallyEq.mp hx').eq_of_nhds
      simp [hx,ez]
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ C) (measure_ne_top ν S)).mp
  change μ.real C ≤ ν.real S
  rw [←integral_indicator_one hC.measurableSet,←integral_indicator_one ho.measurableSet]
  exact (integral_mono ((integrable_const (1:ℝ)).indicator hC.measurableSet)
    (integrable hp) lb).trans ((h g hp).trans
      (integral_mono (integrable hp) ((integrable_const (1:ℝ)).indicator ho.measurableSet) ub))

theorem match_patch (ho : IsOpen D) (h : ∀ g, Probe D g → ∫ x, g x ∂μ = ∫ x, g x ∂ν) :
    μ.restrict D = ν.restrict D := by
  have he (s : Set E) (hs : IsOpen s) : μ.restrict D s = ν.restrict D s := by
    rw [Measure.restrict_apply hs.measurableSet,Measure.restrict_apply hs.measurableSet]
    exact le_antisymm (compare (fun g hg => (h g hg).le) (hs.inter ho) inter_subset_right)
      (compare (fun g hg => (h g hg).ge) (hs.inter ho) inter_subset_right)
  exact ext_of_generate_finite _ BorelSpace.measurable_eq isPiSystem_isOpen he (he univ isOpen_univ)

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.integrable
#print axioms Kasumi.Impact.Envelope.Observation.compare
#print axioms Kasumi.Impact.Envelope.Observation.match_patch
