import ImpactMeasureSigned

/-! Exact set or a two-sided neighbourhood. Zero ambiguity is a measure identity off the closure of all probes. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

open MeasureTheory
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def Possible (t : ℝ) (K : Set (Dual E)) (D S : Set E) (f : E → ℝ) (μ ν : Measure E) :=
  {b : ℝ | ∃ g, CompatibleLaw t K D S f g ∧ IntegrableOn (g-f) D μ ∧
    IntegrableOn (g-f) D ν ∧ response D μ ν (g-f) = b}

theorem interval (hD : IsOpen D) (hK : IsOpen K) (hf : ∀ p ∈ D, TightAt t K f p)
    (hne : μ.restrict (hidden D S) ≠ ν.restrict (hidden D S)) :
    Possible t K D S f μ ν ∈ 𝓝 (0:ℝ) := by
  obtain ⟨g,hg,hn⟩ := unseen hD hne
  have ht : Tendsto (fun b : ℝ => b / response D μ ν g) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 (0:ℝ))).div_const (response D μ ν g)
  filter_upwards [ht.eventually (alternatives hK hf hg)] with b hb
  let a := b / response D μ ν g
  refine ⟨vary f g a, hb, ?_, ?_, ?_⟩
  · simpa only [Pi.sub_apply,vary,add_sub_cancel_left,Pi.sub_def] using
      ((integrable (μ := μ) hg).const_mul a).integrableOn (s := D)
  · simpa only [Pi.sub_apply,vary,add_sub_cancel_left,Pi.sub_def] using
      ((integrable (μ := ν) hg).const_mul a).integrableOn (s := D)
  · rw [response_vary,div_mul_cancel₀ _ hn]

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem unique (hD : IsOpen D) (hf : ∀ p ∈ D, TightAt t K f p)
    (he : μ.restrict (hidden D S) = ν.restrict (hidden D S)) :
    Possible t K D S f μ ν = {0} := by
  ext b
  constructor
  · rintro ⟨g,hg,_,_,rfl⟩
    rw [response_gap hD hf hg,response,he,sub_self]
    rfl
  · rintro (rfl : b = 0)
    refine ⟨f,⟨hf,fun _ _ => .rfl⟩,?_,?_,?_⟩ <;> simp [response,IntegrableOn] <;> exact integrable_zero _ _ _

theorem criterion (hD : IsOpen D) (hK : IsOpen K) (hf : ∀ p ∈ D, TightAt t K f p) :
    Possible t K D S f μ ν = {0} ↔ μ.restrict (hidden D S) = ν.restrict (hidden D S) := by
  refine ⟨fun he => ?_, unique hD hf⟩
  by_contra hn
  have h := interval hD hK hf hn
  rw [he] at h
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp h
  exact (half_pos hε).ne' (hs (show ε/2 ∈ Metric.ball (0:ℝ) ε by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε))

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.interval
#print axioms Kasumi.Impact.Envelope.Observation.unique
#print axioms Kasumi.Impact.Envelope.Observation.criterion
