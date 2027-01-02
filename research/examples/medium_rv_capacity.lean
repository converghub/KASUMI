import medium_rv_attain

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Set Filter
open scoped Topology NNReal


theorem capacity (n : ℕ) (hn : 0 < n) :
    (∀ l : List ℝ, l.length = n → ∀ (T : ℝ) (P : Finset ℝ),
      (∀ t ∈ P, t ∈ Ioc 0 T ∧ total_bias l T t = 0) → P.card ≤ 2*n-1) ∧
    ∃ (l : List ℝ) (T : ℝ) (P : Finset ℝ), l.length = n ∧ 0 < T ∧
      (∀ s ∈ l, Cycle s T 1 (turnVolume s) (fun t => 2*(t-s))
        (turnEnergy s) (fun _ => 1) ∧ ∀ t ≥ 0, 0 < turnEnergy s t) ∧
      (∀ t ∈ Icc 0 T, total_bias l T t = blend l t) ∧
      Flips (blend l) (2*n-1) T ∧ P.card = 2*n-1 ∧
      ∀ t, t ∈ P ↔ t ∈ Ioc 0 T ∧ total_bias l T t = 0 := by
  refine ⟨?_,sharp_reversals n hn⟩
  intro l hl T P hP
  have hne : l ≠ [] := by intro h; simp [h] at hl; omega
  rw [← hl]
  apply blend_upper hne
  intro t ht
  obtain ⟨h,he⟩ := hP t ht
  exact ⟨h.1,(blend_physical l (Ioc_subset_Icc_self h)).symm.trans he⟩

theorem three_changes : Flips (blend [1,12]) 3 24 := by
  refine ⟨12,by norm_num,⟨2,by norm_num,⟨1,by norm_num,show (0:ℝ) < 1 by norm_num,
    ?_⟩,?_⟩,?_⟩ <;> norm_num [blend,part]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.capacity
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.three_changes
