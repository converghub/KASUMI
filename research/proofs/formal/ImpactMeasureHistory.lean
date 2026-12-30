import ImpactMeasureAdaptive

/-! Transcript equivalence, including arbitrary nonlinear postprocessing and a data-dependent number of linear readings. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

open MeasureTheory
variable {ι : Type*} [MeasurableSpace E] [BorelSpace E]
variable (M : ι → Measure E) [∀ i, IsFiniteMeasure (M i)]

variable [FiniteDimensional ℝ E] [Fintype ι]
variable (P : Policy ι) (b w : ι → ℝ)

theorem history_iff (hD : IsOpen D) (hK : IsOpen K) (hf : ∀ p ∈ D, TightAt t K f p) :
    (∀ v ∈ attainable M t K D S f, replies P (b+v) = replies P b →
      w ⬝ᵥ (b+v) = w ⬝ᵥ b) ↔ Recovered M w (catalogue P b) (hidden D S) := by
  simp only [baseline,dotProduct_add,add_eq_left]
  exact sensor_iff M w (catalogue P b) hD hK hf

theorem any_decoder (hD : IsOpen D) (hK : IsOpen K) (hf : ∀ p ∈ D, TightAt t K f p)
    (hn : ¬ Recovered M w (catalogue P b) (hidden D S)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ read : List ℝ → ℝ, ∃ v ∈ attainable M t K D S f,
      replies P (b+v) = replies P b ∧ ε ≤ |read (replies P (b+v)) - w ⬝ᵥ (b+v)| := by
  have hh := shadow M w (catalogue P b) hD hK hf hn
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨d/2,half_pos hd,fun read => ?_⟩
  let e := read (replies P b) - w ⬝ᵥ b
  let u := if 0 ≤ e then -(d/2) else d/2
  have hm : u ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    unfold u
    split <;> simpa [abs_of_pos (half_pos hd)] using half_lt_self hd
  obtain ⟨v,hv,h₁,h₂⟩ := hs hm
  have he := (baseline P b v).mpr h₁
  refine ⟨v,hv,he,?_⟩
  rw [he,dotProduct_add,h₂,←sub_sub]
  change d/2 ≤ |e-u|
  unfold u
  split
  · rename_i hp
    rw [sub_neg_eq_add]
    exact (le_add_of_nonneg_left hp).trans (le_abs_self _)
  · rename_i hp
    exact le_trans (by rw [neg_sub]; exact (le_sub_self_iff _).mpr (not_le.mp hp).le :
      d/2 ≤ -(e-d/2)) (neg_le_abs _)

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.history_iff
#print axioms Kasumi.Impact.Envelope.Observation.any_decoder
