import medium_ann_load

/-! Cells are indexed from the axis outwards. The first jump starts at
zero, and the last force uses zero exterior pressure relative to ambient. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback

variable {n : ℕ}

def jump (f : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  f i - if hi : 0 < i.val then f ⟨i.val-1, by omega⟩ else 0

def force (p : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  p i - if hi : i.val < n then p ⟨i.val+1, by omega⟩ else 0

theorem adjoint (f p : Fin (n+1) → ℝ) :
    (∑ i, f i * force p i) = ∑ i, jump f i * p i := by
  simp only [force, jump, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_last, Fin.val_zero, lt_self_iff_false, dite_false, mul_zero,
    zero_mul, add_zero, zero_add]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [dif_pos (show i.castSucc.val < n from i.isLt),
    dif_pos (show 0 < i.succ.val from Nat.succ_pos _)]
  rfl

theorem force_last (p : Fin (n+1) → ℝ) :
    force p (Fin.last n) = p (Fin.last n) := by
  simp [force]

theorem jump_bounds {q : Fin (n+1) → ℝ} (h : ∀ i, 0 < jump q i) (i : Fin (n+1)) :
    jump q i ≤ q i ∧ q i ≤ q (Fin.last n) := by
  have hm : StrictMono q := by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro j
    have hj := h j.succ
    rw [jump, dif_pos (show 0 < j.succ.val from Nat.succ_pos _)] at hj
    exact sub_pos.mp hj
  have h0 : 0 < q 0 := by simpa [jump] using h 0
  refine ⟨sub_le_self _ ?_, hm.monotone (Fin.le_last i)⟩
  split
  · exact h0.le.trans (hm.monotone (Fin.zero_le _))
  · exact le_rfl

theorem telescope (f : Fin (n+1) → ℝ) :
    (∑ i, jump f i) = f (Fin.last n) := by
  simp only [jump, Finset.sum_sub_distrib]
  conv_lhs =>
    lhs
    rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    rhs
    rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, lt_self_iff_false, dite_false, zero_add, Fin.val_succ,
    Nat.succ_pos, dite_true, Nat.add_sub_cancel]
  exact add_sub_cancel_left _ _

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.adjoint
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.force_last
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.jump_bounds
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.telescope
