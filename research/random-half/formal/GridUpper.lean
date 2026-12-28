import Grid

/-! Explicit cuts and an oriented section-flux identity for closed grids. -/
noncomputable section
namespace Kasumi.Grid

private theorem initial_count {n a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < a)).card = a := by
  refine Eq.trans ?_ (Finset.card_fin a)
  refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj h
    exact Fin.ext (congrArg (@Fin.val a) h)
  · intro i _
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt ha⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩

theorem rect_card {n w a b : ℕ} (ha : a ≤ n) (hb : b ≤ w) :
    (rect n w a b).card = a * b := by
  have h : rect n w a b = (Finset.univ.filter (fun i : Fin n => i.val < a)) ×ˢ
      (Finset.univ.filter (fun j : Fin w => j.val < b)) := by
    ext p
    simp
  rw [h, Finset.card_product, initial_count ha, initial_count hb]

theorem slab_card {n w m : ℕ} (hm : m ≤ w) :
    (slab n w m).card = n * m := by
  have h : slab n w m = rect n w n m := by
    ext p
    simp [p.1.isLt]
  rw [h, rect_card le_rfl hm]

/-- The corner construction reads precisely the cells excluded from the slab. -/
theorem rect_diff {n w m a b : ℕ} (hm : m ≤ w) (ha : a ≤ n) (hb : b ≤ m) :
    (diff (slab n w m) (rect n w a b)).card + a*b = n*m := by
  have sub : rect n w a b ⊆ slab n w m := by
    intro p hp
    exact mem_slab.mpr (lt_of_lt_of_le (mem_rect.mp hp).2 hb)
  rw [diff, Finset.sdiff_eq_empty_iff_subset.mpr sub, Finset.union_empty,
    ← rect_card ha (hb.trans hm), Finset.card_sdiff_add_card_eq_card sub, slab_card hm]

/-- Along a nonempty proper prefix, the only crossing is the outgoing face
of the final cell, even with the terminal self-loop. -/
private theorem gate {w m : ℕ} (hm : 0 < m) (hw : m < w) (j : Fin w) :
    (j.val < m ↔ (next j).val < m) ↔ j ≠ (⟨m-1, by omega⟩ : Fin w) := by
  rw [Ne, Fin.ext_iff]
  unfold next
  split
  · simp only
    constructor
    · intro h hj
      have ht : j.val + 1 = m := hj ▸ Nat.sub_add_cancel hm
      exact (lt_irrefl m) (ht ▸ h.mp (by omega))
    · intro h
      constructor <;> omega
  · rename_i h
    simp only [true_iff]
    intro he
    exact h (by rw [he, Nat.sub_add_cancel hm]; exact hw)

private theorem step_cost {w m : ℕ} (x : ℝ) (hm : 0 < m) (hw : m < w) :
    (∑ j : Fin w, if (j.val < m ↔ (next j).val < m) then (0 : ℝ) else x) = x := by
  simp_rw [gate hm hw]
  simp [ite_not]

private theorem row_bound {w m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hw : m < w) :
    (∑ j : Fin w, if (j.val < m ↔ (next j).val < m) then (0 : ℝ) else x) ≤ x := by
  rcases Nat.eq_zero_or_pos m with h|h
  · simpa [h]
  · exact (step_cost x h hw).le

private theorem sum_initial {n a : ℕ} (ha : a ≤ n) (x : ℝ) :
    (∑ i : Fin n, if i.val < a then x else 0) = (a : ℝ)*x := by
  rw [← Finset.sum_filter, Finset.sum_const, initial_count ha, nsmul_eq_mul]

/-- The upper bound also covers the degenerate empty corner. -/
theorem rect_cut {n w a b : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a < n) (hb : b < w) :
    cut (mesh n w x y hx hy) (rect n w a b) ≤ (a : ℝ)*x + (b : ℝ)*y := by
  rw [cut_split, ← sum_initial ha.le x, ← sum_initial hb.le y]
  apply add_le_add
  · refine Finset.sum_le_sum ?_
    intro i _
    by_cases hi : i.val < a
    · simpa [hi] using row_bound hx hb
    · simp [hi]
  · refine Finset.sum_le_sum ?_
    intro j _
    by_cases hj : j.val < b
    · simpa [hj] using row_bound hy ha
    · simp [hj]

theorem slab_cut {n w m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 0 < m) (hw : m < w) :
    cut (mesh n w x y hx hy) (slab n w m) = (n : ℝ)*x := by
  rw [cut_split]
  simp [step_cost x hm hw, nsmul_eq_mul]

/-- No pressure or constitutive law is needed for this conservation identity. -/
theorem slab_flux {n w m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 0 < m) (hw : m < w) (f : Face n w → ℝ) :
    total (slab n w m) (div (mesh n w x y hx hy) f) =
      ∑ i : Fin n, f (Sum.inl (i, ⟨m-1, by omega⟩)) := by
  rw [divergence_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [mesh, Sum.elim_inl, Sum.elim_inr, id_eq, mem_slab, sub_self,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single_of_mem (⟨m-1, by omega⟩ : Fin w) (Finset.mem_univ _)]
  · have h : (next (⟨m-1, by omega⟩ : Fin w)).val = m := by
      have hs : m - 1 + 1 = m := Nat.sub_add_cancel hm
      simp [next, hs, hw]
    rw [if_pos (show (⟨m-1, by omega⟩ : Fin w).val < m by simp only; omega),
        if_neg (by rw [h]; exact lt_irrefl m), sub_zero]
  · intro j _ hj
    by_cases h : j.val < m
    · rw [if_pos h, if_pos (((gate hm hw j).mpr hj).mp h), sub_self]
    · rw [if_neg h, if_neg (mt ((gate hm hw j).mpr hj).mpr h), sub_self]

end Kasumi.Grid

#print axioms Kasumi.Grid.rect_card
#print axioms Kasumi.Grid.slab_card
#print axioms Kasumi.Grid.rect_diff
#print axioms Kasumi.Grid.rect_cut
#print axioms Kasumi.Grid.slab_cut
#print axioms Kasumi.Grid.slab_flux
