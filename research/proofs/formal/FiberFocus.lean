import FiberBisect

namespace Kasumi.Fiber
open Cut Finset

open Filter Topology
variable {n : ℕ} (L : System n) {I : Box ℚ} (hi : I.1 ≤ I.2)
include hi

theorem nested (k j : ℕ) : (bis L I k).1 ≤ (bis L I j).2 := by
  have hl : Monotone (fun i => (bis L I i).1) := by
    apply monotone_nat_of_le_succ
    intro i
    simp only [bis_succ]
    exact (halves L (ordered L hi i)).1
  have hu : Antitone (fun i => (bis L I i).2) := by
    apply antitone_nat_of_succ_le
    intro i
    simp only [bis_succ]
    exact (halves L (ordered L hi i)).2.2.1
  rcases le_total k j with h|h
  · exact (hl h).trans (ordered L hi j)
  exact (ordered L hi k).trans (hu h)

theorem concentrates : ∃ z, Focus (bis L I) z := by
  let f : ℕ → ℝ := fun i => ((bis L I i).1:ℝ)
  have hb (i : ℕ) : ∀ x ∈ Set.range f, x ≤ ((bis L I i).2:ℝ) := by
    rintro x ⟨k,rfl⟩
    unfold f
    exact_mod_cast nested L hi k i
  refine ⟨sSup (Set.range f),?_,?_⟩
  · intro k
    exact ⟨le_csSup ⟨_,hb 0⟩ (Set.mem_range_self (f:=f) k),
      csSup_le (Set.range_nonempty _) (hb k)⟩
  intro δ hδ
  simp only [narrows L hi]
  exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop
    (width I:ℝ)).eventually_lt_const hδ

namespace Focus
omit hi in
theorem select {B : ℕ → Box ℚ} {z : ℝ} (hf : Focus B z) (f : ℕ → ℕ)
    (hg : ∀ k, k ≤ f k) : Focus (fun k => B (f k)) z := by
  refine ⟨fun _ => hf.covers _,fun δ hδ => ?_⟩
  exact (tendsto_atTop_mono hg tendsto_id).eventually (hf.tight δ hδ)

end Focus
end Kasumi.Fiber
#print axioms Kasumi.Fiber.nested
#print axioms Kasumi.Fiber.concentrates
#print axioms Kasumi.Fiber.Focus.select
