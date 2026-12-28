import Grid

/-! Every nonconstant row and column costs at least one internal face.
Given one constant row, rows can agree with the chosen slab on more
than the baseline only in columns that also change. -/

noncomputable section
namespace Kasumi.Grid

private def changes {n : ℕ} (p : Fin n → Prop) : Prop :=
  ∃ j : Fin n, ¬ (p j ↔ p (next j))

private theorem uniform_line {n : ℕ} (p : Fin n → Prop) (h : ¬ changes p)
    (i j : Fin n) : p i ↔ p j := by
  have hstep (k : Fin n) : p k ↔ p (next k) := not_not.mp (fun hn => h ⟨k,hn⟩)
  have same (a : ℕ) (ha : a < n) : p ⟨a,ha⟩ ↔ p ⟨0,Nat.zero_lt_of_lt ha⟩ := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have ha' : a < n := Nat.lt_of_succ_lt ha
      have hs := hstep ⟨a,ha'⟩
      rw [show next (⟨a,ha'⟩ : Fin n) = ⟨a+1,ha⟩ from dif_pos ha] at hs
      exact hs.symm.trans (ih ha')
  exact (same i i.isLt).trans (same j j.isLt).symm

private theorem line_cost {n w : ℕ} (p : Fin n → Fin w → Prop)
    [∀ i, DecidablePred (p i)] (H : Finset (Fin n))
    (hits : ∀ i ∈ H, changes (p i)) {x : ℝ} (hx : 0 ≤ x) :
    (H.card : ℝ) * x ≤
      ∑ i, ∑ j, if (p i j ↔ p i (next j)) then (0 : ℝ) else x := by
  let cost (i : Fin n) (j : Fin w) : ℝ := if (p i j ↔ p i (next j)) then 0 else x
  have hn (i j) : 0 ≤ cost i j := by unfold cost; split; exact le_rfl; exact hx
  calc
    _ = ∑ _i ∈ H, x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ H, ∑ j, cost i j := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨j,hj⟩ := hits i hi
      have he : cost i j = x := if_neg hj
      exact he.symm.le.trans (Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ j))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
      (fun i _ _ => Finset.sum_nonneg (fun j _ => hn i j))

/-- If a row is constant off a set of columns, then this set together
with its discrepancies from the slab has size at least m. -/
private theorem cover {w m : ℕ} (hw : 2 * m ≤ w) (p : Fin w → Prop)
    (D T : Finset (Fin w))
    (miss : ∀ j, j ∈ D ↔ (j.val < m ∧ ¬ p j) ∨ (p j ∧ ¬ j.val < m))
    (c : Prop) (same : ∀ j ∉ T, p j ↔ c) :
    m ≤ D.card + T.card := by
  classical
  let f : Fin m → Fin w := fun j =>
    ⟨j.val + (if c then m else 0), by split <;> omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val hab))
  have sub : Finset.univ.image f ⊆ D ∪ T := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_union, miss]
    by_cases h : f a ∈ T
    · exact Or.inr h
    left
    rw [same _ h]
    by_cases hc : c
    · right
      refine ⟨hc,?_⟩
      simp [f,hc]
    · left
      refine ⟨?_,hc⟩
      simp [f,hc]
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le D T)
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_fin] at h

private theorem sum_rows {n w : ℕ} (D : Finset (Cell n w)) :
    (∑ i : Fin n, (Finset.univ.filter (fun j : Fin w => (i,j) ∈ D)).card) = D.card := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type' (fun i j => if (i,j) ∈ D then (1:ℕ) else 0)]
  simp

/-- If the target slab has width at most half the box, every competing
cut either costs at least as much as the slab, or dominates a rectangle
with side lengths a,b in both boundary cost and Hamming distance. -/
theorem grid_lower {n w m : ℕ} (hm : 0 < m) (hw : 2 * m ≤ w)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (B : Finset (Cell n w)) :
    (n : ℝ) * x ≤ cut (mesh n w x y hx hy) B ∨
    ∃ a b : ℕ, a < n ∧ b ≤ m ∧ n*m ≤ (diff (slab n w m) B).card + a*b ∧
      (a : ℝ)*x + (b : ℝ)*y ≤ cut (mesh n w x y hx hy) B := by
  classical
  let H := Finset.univ.filter (fun i : Fin n => changes (fun j : Fin w => (i,j) ∈ B))
  let V := Finset.univ.filter (fun j : Fin w => changes (fun i : Fin n => (i,j) ∈ B))
  have cost : (H.card : ℝ) * x + (V.card : ℝ) * y ≤ cut (mesh n w x y hx hy) B := by
    rw [cut_split]
    exact add_le_add
      (line_cost (fun i j => (i,j) ∈ B) H (fun _ hi => (Finset.mem_filter.mp hi).2) hx)
      (line_cost (fun j i => (i,j) ∈ B) V (fun _ hj => (Finset.mem_filter.mp hj).2) hy)
  by_cases hall : H = Finset.univ
  · left
    rw [hall, Finset.card_fin] at cost
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hy)).trans cost
  right
  have hlt : H.card < n := by simpa using (Finset.card_lt_iff_ne_univ H).mpr hall
  let b := min m V.card
  refine ⟨H.card,b,hlt,min_le_left _ _,?_,?_⟩
  · obtain ⟨i₀,hi₀⟩ : ∃ i : Fin n, i ∉ H := by
      by_contra! hf
      exact hall (Finset.ext (fun i => by simp [hf i]))
    let j₀ : Fin w := ⟨0,by omega⟩
    have row (i : Fin n) (hi : i ∉ H) (j : Fin w) : (i,j) ∈ B ↔ (i,j₀) ∈ B :=
      uniform_line (fun k => (i,k) ∈ B)
        (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)) j j₀
    let D := diff (slab n w m) B
    let Drow (i : Fin n) := Finset.univ.filter (fun j : Fin w => (i,j) ∈ D)
    have hrow (i : Fin n) :
        m ≤ (Drow i).card + if i ∈ H then b else 0 := by
      have hD (j) : j ∈ Drow i ↔
          (j.val < m ∧ (i,j) ∉ B) ∨ ((i,j) ∈ B ∧ ¬ j.val < m) := by
        simp [Drow,D,mem_diff]
      by_cases hi : i ∈ H
      · rw [if_pos hi]
        have hcov := cover hw (fun j => (i,j) ∈ B) (Drow i) V hD ((i₀,j₀) ∈ B)
          (fun j hj => (uniform_line (fun k => (k,j) ∈ B)
            (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)) i i₀).trans (row i₀ hi₀ j))
        dsimp [b]
        omega
      · rw [if_neg hi]
        exact cover hw (fun j => (i,j) ∈ B) (Drow i) ∅ hD ((i,j₀) ∈ B)
          (fun j _ => row i hi j)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_ite_mem _ H (fun _ => b), Finset.univ_inter, Finset.sum_const, smul_eq_mul,
      sum_rows D] at hs
    exact hs
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show b ≤ V.card from min_le_right _ _)) hy)).trans cost

end Kasumi.Grid
#print axioms Kasumi.Grid.grid_lower
