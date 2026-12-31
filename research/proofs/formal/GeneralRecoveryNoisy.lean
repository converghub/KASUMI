import GeneralRecoveryBudget

/-!
The sharp heterogeneous error test for uncertain totals. The proof also
classifies the case in which all output coordinates are sign restricted.
-/
noncomputable section
namespace Kasumi.General.Recovery

variable {ι : Type*} [Fintype ι]

/-- If all coordinates have a sign restriction, the zero truth paired
with a negative report already prevents exact balance. -/
theorem noisy_floor_required (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hδ : 0 ≤ δ) (h : NoisySections pos r b δ) :
    δ = 0 ∨ ∃ i, ¬pos i := by
  classical
  by_cases hp : ∃ i, ¬pos i
  · exact Or.inr hp
  have hall (i : ι) : pos i := by
    by_contra hi
    exact hp ⟨i, hi⟩
  obtain ⟨a, ha, hb⟩ := h (-δ)
  have z : |(∑ _ : ι, (0 : ℝ)) - -δ| ≤ δ := by
    rw [Finset.sum_const_zero, zero_sub, neg_neg, abs_of_nonneg hδ]
  have hz := hb (fun _ => 0) z (fun i => ⟨le_rfl, mul_nonneg zero_le_two (hr i)⟩)
  have lower : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => (hz i).2 (hall i)
  exact Or.inl (by linarith only [ha, lower, hδ])

variable [Nonempty ι]

/-- The complete characterization allows any mask and arbitrary real
reports, including impossible reports. -/
theorem noisy_universal_iff (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hδ : 0 ≤ δ) :
    NoisyUniversal pos r b δ ↔ (δ = 0 ∨ ∃ i, ¬pos i) ∧ NoisyBudget pos r b δ := by
  constructor
  · intro h
    have sections := noisy_sections_of_universal pos r b δ h
    exact ⟨noisy_floor_required pos r b δ hr hδ sections,
      noisy_budget_of_sections pos r b δ hr hδ sections⟩
  rintro ⟨(he | free), cost⟩
  · subst δ
    exact (zero_universal _ _ _).mpr
      (universal_of_budget pos r b ((zero_budget _ _ _).mp cost))
  exact noisy_universal_of_budget pos r b δ free cost

/-- A single family of slabs, cut from the same nonnegative box,
tests every possible observation fibre with the stated bounds. -/
theorem noisy_sections_iff (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hδ : 0 ≤ δ) :
    NoisySections pos r b δ ↔ NoisyUniversal pos r b δ := by
  refine ⟨fun h => ?_, noisy_sections_of_universal pos r b δ⟩
  exact (noisy_universal_iff pos r b δ hr hδ).mpr
    ⟨noisy_floor_required pos r b δ hr hδ h, noisy_budget_of_sections pos r b δ hr hδ h⟩

/-- A single signed coordinate removes the obstruction from negative
reports. The remaining tests involve only the mask and the error budgets. -/
theorem noisy_budget_iff (pos : ι → Prop) (r b : ι → ℝ) (δ : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hδ : 0 ≤ δ) (free : ∃ i, ¬pos i) :
    NoisyBudget pos r b δ ↔ NoisyUniversal pos r b δ := by
  rw [noisy_universal_iff pos r b δ hr hδ, and_iff_right (Or.inr free)]

end Kasumi.General.Recovery
#print axioms Kasumi.General.Recovery.noisy_floor_required
#print axioms Kasumi.General.Recovery.noisy_universal_iff
#print axioms Kasumi.General.Recovery.noisy_sections_iff
#print axioms Kasumi.General.Recovery.noisy_budget_iff
