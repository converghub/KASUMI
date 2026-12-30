import ImpactMeasureAnnihilate

/-! Every compatible change lies in the same measurement subspace; every vector in the subspace is attainable locally. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

open MeasureTheory
variable {ι : Type*} [MeasurableSpace E] [BorelSpace E]
variable (M : ι → Measure E) [∀ i, IsFiniteMeasure (M i)]

variable [Fintype ι] {v : ι → ℝ}

def change (D : Set E) (h : E → ℝ) : ι → ℝ := moment (fun i => (M i).restrict D) h

def attainable (t : ℝ) (K : Set (Dual E)) (D S : Set E) (f : E → ℝ) :=
  {v | ∃ g, CompatibleLaw t K D S f g ∧ (∀ i, IntegrableOn (g-f) D (M i)) ∧ change M D (g-f) = v}

omit [Fintype ι] [∀ i, IsFiniteMeasure (M i)] in
theorem localize (hD : IsOpen D) (hf : ∀ p ∈ D, TightAt t K f p)
    (hg : CompatibleLaw t K D S f g) :
    change M D (g-f) = change M (hidden D S) (g-f) := by
  ext i
  simpa [response,change,moment] using response_gap (μ := M i) (ν := 0) hD hf hg

omit [∀ i, IsFiniteMeasure (M i)] in
theorem necessary (hD : IsOpen D) (hf : ∀ p ∈ D, TightAt t K f p)
    (hv : v ∈ attainable M t K D S f) : Allowed M (hidden D S) v := by
  obtain ⟨g,hg,hi,rfl⟩ := hv
  intro w hw
  rw [localize M hD hf hg,change,dot_moment _ _ (fun i => (hi i).mono_set (s := hidden D S)
    (fun _ h => h.1)),restriction,restriction]
  rw [show (halfPopulation M w).restrict (hidden D S) = _ from hw,sub_self]

omit [Fintype ι] [BorelSpace E] [∀ i, IsFiniteMeasure (M i)] in
theorem probe_change (f : E → ℝ) (hg : Probe (hidden D S) g) (a : ℝ) :
    change M D (vary f g a-f) = a • moment M g := by
  ext i
  have e : ∫ x in D, g x ∂M i = ∫ x, g x ∂M i :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      (not_mem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport g from fun ht =>
        hx (hg.2.2 ht).1)).eq_of_nhds
  simp only [change,moment,Pi.sub_apply,vary,add_sub_cancel_left,integral_const_mul,
    e,Pi.smul_apply,smul_eq_mul]

variable [FiniteDimensional ℝ E]

theorem realize (hD : IsOpen D) (hK : IsOpen K) (hf : ∀ p ∈ D, TightAt t K f p)
    (hv : Allowed M (hidden D S) v) :
    ∀ᶠ a in 𝓝 (0:ℝ), a • v ∈ attainable M t K D S f := by
  obtain ⟨g,hg,rfl⟩ := (synthesize M (hidden_open hD)).mp hv
  filter_upwards [alternatives hK hf hg] with a ha
  refine ⟨vary f g a,ha,fun i => ?_,probe_change M f hg a⟩
  simpa only [Pi.sub_def,vary,add_sub_cancel_left] using
    ((integrable (μ := M i) hg).const_mul a).integrableOn (s := D)

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.localize
#print axioms Kasumi.Impact.Envelope.Observation.necessary
#print axioms Kasumi.Impact.Envelope.Observation.probe_change
#print axioms Kasumi.Impact.Envelope.Observation.realize
