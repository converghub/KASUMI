import ImpactMeasureHidden

/-! A continuum observability theorem. Oppositely weighted populations cancel exactly on unseen states or allow two-sided shifts. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

open MeasureTheory
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]


def response (D : Set E) (μ ν : Measure E) (g : E → ℝ) :=
  (∫ x in D, g x ∂μ) - (∫ x in D, g x ∂ν)

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem response_gap (hD : IsOpen D) (hf : ∀ p ∈ D, TightAt t K f p)
    (hg : CompatibleLaw t K D S f g) :
    response D μ ν (g-f) = response (hidden D S) μ ν (g-f) := by
  have eq (ρ : Measure E) : ∫ x in D, (g-f) x ∂ρ = ∫ x in hidden D S, (g-f) x ∂ρ := by
    have e : (hidden D S).indicator (g-f) = D.indicator (g-f) := by
      ext x
      by_cases hx : x ∈ D
      · by_cases hs : x ∈ closure S
        · simp [hidden,hx,hs,close_gap hf hg hx hs]
        simp [hidden,hx,hs]
      · simp [hidden,hx]
    rw [←integral_indicator hD.measurableSet,←integral_indicator (hidden_open hD).measurableSet,e]
  rw [response,response,eq μ,eq ν]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem response_vary (f g : E → ℝ) (a : ℝ) :
    response D μ ν (vary f g a-f) = a*response D μ ν g := by
  simp only [response, Pi.sub_apply,vary,add_sub_cancel_left,integral_const_mul,mul_sub]

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem response_probe (h : Probe (hidden D S) g) :
    response D μ ν g = (∫ x, g x ∂μ) - (∫ x, g x ∂ν) := by
  have z (x : E) (hx : x ∉ D) : g x = 0 :=
    (not_mem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport g from fun hh =>
      hx (h.2.2 hh).1)).eq_of_nhds
  rw [response,setIntegral_eq_integral_of_forall_compl_eq_zero z,
    setIntegral_eq_integral_of_forall_compl_eq_zero z]

theorem unseen (hD : IsOpen D) (h : μ.restrict (hidden D S) ≠ ν.restrict (hidden D S)) :
    ∃ g, Probe (hidden D S) g ∧ response D μ ν g ≠ 0 := by
  by_contra! hn
  apply h
  apply match_patch (hidden_open hD)
  intro g hg
  exact sub_eq_zero.mp ((response_probe hg).symm.trans (hn g hg))

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.response_gap
#print axioms Kasumi.Impact.Envelope.Observation.response_vary
#print axioms Kasumi.Impact.Envelope.Observation.response_probe
#print axioms Kasumi.Impact.Envelope.Observation.unseen
