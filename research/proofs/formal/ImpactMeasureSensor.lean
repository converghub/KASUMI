import ImpactMeasureContrasts

/-! Exact identifiability under any finite collection of linear sensors. The sharp obstruction holds at every stable law. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

open MeasureTheory
variable {ι : Type*} [MeasurableSpace E] [BorelSpace E]
variable (M : ι → Measure E) [∀ i, IsFiniteMeasure (M i)]

variable [FiniteDimensional ℝ E] [Fintype ι] {κ : Type*} [Fintype κ]
variable (w : ι → ℝ) (A : κ → ι → ℝ)

def Recovered (U : Set E) : Prop := ∃ c, Balanced M (residual w A c) U

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [∀ i, IsFiniteMeasure (M i)] in
theorem formula {v : ι → ℝ} (hv : Allowed M D v)
    {c : κ → ℝ} (h : Balanced M (residual w A c) D) :
    w ⬝ᵥ v = ∑ j, c j * (A j ⬝ᵥ v) :=
  sub_eq_zero.mp ((residual_eval w A c v).symm.trans (hv _ h))

theorem missed (hD : IsOpen D) (hn : ¬ Recovered M w A D) :
    ∃ v, Allowed M D v ∧ (∀ j, A j ⬝ᵥ v = 0) ∧ w ⬝ᵥ v ≠ 0 := by
  by_contra! h
  have hz (g : tests D) : (∀ j, A j ⬝ᵥ sense M D g = 0) → w ⬝ᵥ sense M D g = 0 :=
    h _ ((synthesize M hD).mpr ⟨g.val,g.property,rfl⟩)
  obtain ⟨c,hc⟩ := factors (sense M D) w A hz
  exact hn ⟨c,(annihilate M _ hD).mp (fun g hg => hc ⟨g,hg⟩)⟩

theorem shadow (hD : IsOpen D) (hK : IsOpen K) (hf : ∀ p ∈ D, TightAt t K f p)
    (hn : ¬ Recovered M w A (hidden D S)) :
    ∀ᶠ b : ℝ in 𝓝 0, ∃ v ∈ attainable M t K D S f, (∀ j, A j ⬝ᵥ v = 0) ∧ w ⬝ᵥ v = b := by
  obtain ⟨v,hv,hA,hw⟩ := missed M w A (hidden_open hD) hn
  have ht : Tendsto (fun b : ℝ => b / (w ⬝ᵥ v)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 (0:ℝ))).div_const (w ⬝ᵥ v)
  filter_upwards [ht.eventually (realize M hD hK hf hv)] with b hb
  refine ⟨_,hb,fun j => ?_,?_⟩
  · rw [dotProduct_smul,hA,smul_zero]
  · rw [dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hw]

theorem sensor_iff (hD : IsOpen D) (hK : IsOpen K) (hf : ∀ p ∈ D, TightAt t K f p) :
    (∀ v ∈ attainable M t K D S f, (∀ j, A j ⬝ᵥ v = 0) → w ⬝ᵥ v = 0) ↔
    Recovered M w A (hidden D S) := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (shadow M w A hD hK hf hn)
    have hm : ε/2 ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    obtain ⟨v,hv,ho,he⟩ := hs hm
    exact (half_pos hε).ne' (he.symm.trans (h v hv ho))
  · rintro ⟨c,hc⟩ v hv hz
    rw [formula M w A (necessary M hD hf hv) hc]
    simp [hz]

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.formula
#print axioms Kasumi.Impact.Envelope.Observation.missed
#print axioms Kasumi.Impact.Envelope.Observation.shadow
#print axioms Kasumi.Impact.Envelope.Observation.sensor_iff
