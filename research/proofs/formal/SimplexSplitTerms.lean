import SimplexPicks

/-! Expand one tensor restriction into the choices of moved occurrences.
Away from the selected positions the old row is unchanged. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d p : ℕ} {i j : Side (Fin d)} {w v : Row d p}
  {T : Finset (Fin p)}

def choiceProduct (i j : Side (Fin d)) (r u : ℤ) (w v : Row d p)
    (T : Finset (Fin p)) :=
  (∏ k ∈ univ \ positions w i, if v k = w k then r+u else 0) *
  ((∏ k ∈ T, if v k = j then r else 0) *
  (∏ k ∈ positions w i \ T, if v k = i then u else 0))

theorem entry_moved (i j b : Side (Fin d)) (r u : ℤ) :
    splitEntry i j r u i b = (if b = j then r else 0) + (if b = i then u else 0) := by
  simp only [splitEntry,eq_comm (a := i) (b := b),if_pos rfl]
  split_ifs <;> ring

theorem entry_outside {a i : Side (Fin d)} (ha : a ≠ i) (j b : Side (Fin d)) (r u : ℤ) :
    splitEntry i j r u a b = if b = a then r+u else 0 := by
  rw [splitEntry,if_neg ha,add_zero]
  simp only [eq_comm (a := b) (b := a)]

theorem kernel_powerset (i j : Side (Fin d)) (r u : ℤ) (w v : Row d p) :
    (∏ k, splitEntry i j r u (w k) (v k)) =
      ∑ T ∈ (positions w i).powerset, choiceProduct i j r u w v T := by
  have h : positions w i ⊆ univ := subset_univ _
  have ha : (∏ k ∈ positions w i, splitEntry i j r u (w k) (v k)) =
      ∏ k ∈ positions w i, ((if v k = j then r else 0) + (if v k = i then u else 0)) := by
    refine prod_congr rfl fun k hk => ?_
    rw [(mem_filter.mp hk).2,entry_moved]
  have hb : (∏ k ∈ univ \ positions w i, splitEntry i j r u (w k) (v k)) =
      ∏ k ∈ univ \ positions w i, if v k = w k then r+u else 0 := by
    refine prod_congr rfl fun k hk => entry_outside ?_ j _ _ _
    exact fun he => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
  rw [← prod_sdiff h,ha,hb,prod_add,mul_sum]
  rfl

theorem choice_ne (i j : Side (Fin d)) (r u : ℤ) (w v : Row d p)
    (hne : v ≠ replaceAt w j T) : choiceProduct i j r u w v T = 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  unfold choiceProduct
  by_cases h : k ∈ T
  · rw [replaceAt,if_pos h] at hk
    rw [prod_eq_zero h (f := fun l => if v l = j then r else 0) (if_neg hk),zero_mul,mul_zero]
  rw [replaceAt,if_neg h] at hk
  by_cases hs : k ∈ positions w i
  · rw [(mem_filter.mp hs).2] at hk
    rw [prod_eq_zero (mem_sdiff.mpr ⟨hs,h⟩) (f := fun l => if v l = i then u else 0)
      (if_neg hk),mul_zero,mul_zero]
  rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _,hs⟩)
    (f := fun l => if v l = w l then r+u else 0) (if_neg hk),zero_mul]

theorem choice_main (i j : Side (Fin d)) (r u : ℤ) (w : Row d p)
    (hT : T ⊆ positions w i) :
    choiceProduct i j r u w (replaceAt w j T) T =
      (r+u)^(p-(positions w i).card) * (r^T.card * u^((positions w i).card - T.card)) := by
  have hu : positions w i ⊆ univ := subset_univ _
  unfold choiceProduct
  rw [show p-(positions w i).card = (univ : Finset (Fin p)).card - (positions w i).card by simp,
    ← card_sdiff hu,← card_sdiff hT,← prod_const,← prod_const,← prod_const]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (congrArg₂ (· * ·)
    (prod_congr rfl ?_) (prod_congr rfl ?_))
  · intro k hk
    have hn : k ∉ T := fun he => (mem_sdiff.mp hk).2 (hT he)
    rw [replaceAt,if_neg hn,if_pos rfl]
  · intro k hk
    rw [replaceAt,if_pos hk,if_pos rfl]
  · intro k hk
    rw [replaceAt,if_neg (mem_sdiff.mp hk).2,if_pos (mem_filter.mp (mem_sdiff.mp hk).1).2]

theorem child_expansion (i j : Side (Fin d)) (r u : ℤ) (h : Row d p → ℤ) (w : Row d p) :
    childNet i j r u h w =
      u * ∑ T ∈ (positions w i).powerset, h (replaceAt w j T) *
        ((r+u)^(p-(positions w i).card) * (r^T.card * u^((positions w i).card-T.card))) := by
  simp only [childNet,kernel_powerset,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  have ht := mem_powerset.mp hT
  rw [sum_eq_single_of_mem (replaceAt w j T) (mem_univ _) (fun v _ hv => by
    rw [choice_ne i j r u w v hv,mul_zero,mul_zero]),choice_main i j r u w ht]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.entry_moved
#print axioms Kasumi.Simplex.entry_outside
#print axioms Kasumi.Simplex.kernel_powerset
#print axioms Kasumi.Simplex.choice_ne
#print axioms Kasumi.Simplex.choice_main
#print axioms Kasumi.Simplex.child_expansion
