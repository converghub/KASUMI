import SimplexSplitTerms

/-! The actual compressed integer stencil for the child net. The
power u^(c-k+1) contains one extra u from the child measure. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d p : ℕ}

def restrictionWeight (p c k : ℕ) (r u : ℤ) :=
  (Nat.choose c k : ℤ) * r^k * u^(c-k+1) * (r+u)^(p-c)

def restrictionRow (i j : Side (Fin d)) (r u : ℤ) (h : Row d p → ℤ) (w : Row d p)
    (pick : ℕ → Finset (Fin p)) :=
  ∑ k ∈ range ((positions w i).card + 1), restrictionWeight p (positions w i).card k r u *
    h (sortedWord (replaceAt w j (pick k)))

theorem restrict_row (i j : Side (Fin d)) (r u : ℤ) {h : Row d p → ℤ}
    (hh : RowSymmetric h) (w : Row d p) (pick : ℕ → Finset (Fin p))
    (hp : ∀ k ≤ (positions w i).card, pick k ∈ powersetCard k (positions w i)) :
    childNet i j r u h w = restrictionRow i j r u h w pick := by
  rw [child_expansion,sum_powerset,mul_sum,restrictionRow]
  refine sum_congr rfl fun k hk => ?_
  let S := positions w i
  have hc := mem_powersetCard.mp (hp k (Nat.le_of_lt_succ (mem_range.mp hk)))
  have he (T : Finset (Fin p)) (hT : T ∈ powersetCard k S) :
      h (replaceAt w j T)*((r+u)^(p-S.card)*(r^T.card*u^(S.card-T.card))) =
      h (sortedWord (replaceAt w j (pick k))) * ((r+u)^(p-S.card)*(r^k*u^(S.card-k))) := by
    have ht := mem_powersetCard.mp hT
    have hm := choice_invariant ht.1 hc.1 (ht.2.trans hc.2.symm) j
    rw [ht.2,hh _ _ hm,hh _ _ (sorted_spec _).1]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard,restrictionWeight,pow_succ]
  unfold S
  ring

theorem compressed_child (i j : Side (Fin d)) (r u : ℤ) {h : Row d p → ℤ}
    (hh : RowSymmetric h) {f : Side (Fin d)} (hj : j ≠ f)
    (w : Row d p) (hw : w ∈ faceRows f p) :
    ∃ pick : ℕ → Finset (Fin p), childNet i j r u h w = restrictionRow i j r u h w pick ∧
      ∀ k ≤ (positions w i).card, pick k ∈ powersetCard k (positions w i) ∧
        sortedWord (replaceAt w j (pick k)) ∈ faceRows f p := by
  obtain ⟨pick,hp⟩ := select_positions (positions w i)
  exact ⟨pick,restrict_row i j r u hh w pick hp,fun k hk =>
    ⟨hp k hk,sorted_change hw hj _⟩⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.restrict_row
#print axioms Kasumi.Simplex.compressed_child
