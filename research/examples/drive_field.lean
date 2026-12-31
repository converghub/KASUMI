import drive_regular

noncomputable section
namespace Kasumi.Drive
open Coupled General Set

/-- Compact windows need not be convex. The derivative bound is used
only on a line at fixed space-time position. -/
theorem compact_sides {E F C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype C]
    {f : ℝ × E → C → F} {l u : ℝ} {W : Set E} (hW : IsCompact W)
    (h : ∀ z ∈ Icc l u ×ˢ W, ContDiffAt ℝ 1 f z) :
    ∃ L J : ℝ, 0 ≤ L ∧ 0 ≤ J ∧
      (∀ c p, p ∈ W → ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
        dist (f (x,p) c) (f (y,p) c) ≤ L * |x-y|) ∧
      (∀ c d p, p ∈ W → ∀ y ∈ Icc l u,
        dist (f (y,p) c) (f (y,p) d) ≤ J) := by
  have hk : IsCompact (Icc l u ×ˢ W) := isCompact_Icc.prod hW
  have hD : ContinuousOn (fderiv ℝ f) (Icc l u ×ˢ W) := fun z hz =>
    ((h z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  let jump : ℝ × E → C → C → F := fun z i j => f z i - f z j
  have hJ : ContinuousOn jump (Icc l u ×ˢ W) := by
    intro z hz
    have hf := contDiffAt_pi.mp (h z hz)
    have hj : ContDiffAt ℝ 1 jump z := contDiffAt_pi.mpr fun i =>
      contDiffAt_pi.mpr fun j => (hf i).sub (hf j)
    exact hj.continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn hD
  obtain ⟨J,hj⟩ := hk.exists_bound_of_continuousOn hJ
  refine ⟨max L 0, max J 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro c p hp x hx y hy
    have hsub : Icc l u ×ˢ ({p} : Set E) ⊆ Icc l u ×ˢ W :=
      prod_mono (Subset.refl _) (singleton_subset_iff.mpr hp)
    have hc : Convex ℝ (Icc l u ×ˢ ({p} : Set E)) :=
      (convex_Icc l u).prod (convex_singleton p)
    have he := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (h z (hsub hz)).differentiableAt le_rfl)
      (fun z hz => (hL z (hsub hz)).trans (le_max_left _ (0 : ℝ)))
      (x := (y,p)) (y := (x,p)) ⟨hy,rfl⟩ ⟨hx,rfl⟩
    refine (dist_le_pi_dist (f (x,p)) (f (y,p)) c).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm, Prod.dist_eq] at he
    simpa [Real.dist_eq] using he
  · intro c d p hp y hy
    rw [dist_eq_norm]
    exact (norm_le_pi_norm (jump (y,p) c) d).trans ((norm_le_pi_norm (jump (y,p)) c).trans
      ((hj (y,p) ⟨hy,hp⟩).trans (le_max_left _ _)))

/-- Every entry in the bulk metric is controlled on both extensions.
The constants may depend on the interval and the observation window. -/
theorem field_bounds (M Y Z : ℝ) {b a l u : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hl : 1 < l) {W : Set X} (hW : IsCompact W) (ht : ∀ p ∈ W, 0 ≤ p 0) :
    ∃ L J : ℝ, 0 ≤ L ∧ 0 ≤ J ∧
      (∀ c p, p ∈ W → ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
        dist (Validation.Moving.bulk (field M Y Z b a x) c p)
          (Validation.Moving.bulk (field M Y Z b a y) c p) ≤ L * |x-y|) ∧
      (∀ c d p, p ∈ W → ∀ y ∈ Icc l u,
        dist (Validation.Moving.bulk (field M Y Z b a y) c p)
          (Validation.Moving.bulk (field M Y Z b a y) d p) ≤ J) := by
  apply compact_sides (f := fun z : ℝ × X => fun c =>
    Validation.Moving.bulk (field M Y Z b a z.1) c z.2) hW
  intro z hz
  exact contDiffAt_pi.mpr fun c =>
    Regular.bulkC1 M Y Z c hb ha (hl.trans_le hz.1.1) (ht z.2 hz.2)

end Kasumi.Drive
end

#print axioms Kasumi.Drive.compact_sides
#print axioms Kasumi.Drive.field_bounds
