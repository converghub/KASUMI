import quad_allocate_threshold

/-! Least total precision for a strict tolerance. Compute a dyadic
threshold and use at most n ordinary greedy steps to finish. Costs
measure the prescribed per-coordinate precision, before guard bits. -/

namespace Kasumi.Quadrature.Allocation
open Numeric

variable {n : ℕ}

/-- Address both tie breaks. Select the first affordable budget and
the greedy vector at that budget. -/
def Solves [NeZero n] (w : Fin n → ℚ) (τ : ℚ) (j : Fin n → ℕ) : Prop :=
  cost w j < τ ∧ (∀ v, cost w v < τ → (∑ i, j i) ≤ ∑ i, v i) ∧
    greedy w (∑ i, j i) = j

theorem uniform_lt {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ) :
    cost w (fun _ => strictBitCount (∑ i, w i) τ) < τ := by
  have h := (strictBitCount_iff (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => hw i)) ht _).mp le_rfl
  simpa only [cost,div_eq_mul_inv,Finset.sum_mul] using h

variable [NeZero n]

def finish (w : Fin n → ℚ) (τ : ℚ) : ℕ → Vector ℕ n → Vector ℕ n
  | 0, v => v
  | r+1, v => if cost w v.get < τ then v else finish w τ r (advance w v)

theorem finish_spec {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} {r k : ℕ}
    (hl : ∀ j, cost w j < τ → k ≤ ∑ i, j i)
    (hu : cost w (greedy w (k+r)) < τ) {v : Vector ℕ n} (hv : v.get = greedy w k) :
    Solves w τ (finish w τ r v).get := by
  induction r generalizing k v with
  | zero =>
    rw [finish,hv]
    rw [Nat.add_zero] at hu
    exact ⟨hu,by rw [greedy_spent]; exact hl,by rw [greedy_spent]⟩
  | succ r ih =>
    rw [finish,hv]
    split
    · rename_i h
      rw [hv]
      exact ⟨h,by rw [greedy_spent]; exact hl,by rw [greedy_spent]⟩
    · rename_i h
      refine ih (k := k+1) ?_ ?_ ?_
      · intro j hj
        exact Nat.lt_of_not_ge fun e => h ((greedy_min hw e).trans_lt hj)
      · rwa [show k+1+r = k+(r+1) by omega]
      rw [advance_eq,hv,greedy_succ]

def vector (w : Fin n → ℚ) (τ : ℚ) : Vector ℕ n :=
  finish w τ n (Vector.ofFn (level w τ (index w τ)))

def choose (w : Fin n → ℚ) (τ : ℚ) : Fin n → ℕ := (vector w τ).get

theorem choose_spec {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ) :
    Solves w τ (choose w τ) := by
  rw [choose,vector]
  refine finish_spec hw (fun _ hv => index_lower hw ht hv) ?_ ?_
  · exact (greedy_min hw (level_budget hw ht (index w τ))).trans_lt (index_upper hw ht)
  rw [materialize,level_eq hw ht]

theorem choose_lt {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ) :
    cost w (choose w τ) < τ := (choose_spec hw ht).1

theorem choose_min {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    {j : Fin n → ℕ} (hj : cost w j < τ) : (∑ i, choose w τ i) ≤ ∑ i, j i :=
  (choose_spec hw ht).2.1 _ hj

theorem choose_greedy {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ) :
    greedy w (∑ i, choose w τ i) = choose w τ := (choose_spec hw ht).2.2

theorem choose_le {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ) :
    (∑ i, choose w τ i) ≤ n * strictBitCount (∑ i, w i) τ := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    using choose_min hw ht (uniform_lt hw ht)

theorem choose_bracket {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ) :
    let k := ∑ i, level w τ (index w τ) i
    k ≤ (∑ i, choose w τ i) ∧ (∑ i, choose w τ i) ≤ k+n :=
  ⟨index_lower hw ht (choose_lt hw ht),
    (choose_min hw ht (index_upper hw ht)).trans (level_budget hw ht _)⟩

theorem choose_iff {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ) (k : ℕ) :
    (∑ i, choose w τ i) ≤ k ↔ ∃ j, (∑ i, j i) ≤ k ∧ cost w j < τ :=
  ⟨fun h => ⟨_,h,choose_lt hw ht⟩,fun ⟨_,h,hj⟩ => (choose_min hw ht hj).trans h⟩

theorem greedy_lt_iff {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    (k : ℕ) : cost w (greedy w k) < τ ↔ (∑ i, choose w τ i) ≤ k := by
  refine ⟨fun h => ?_,fun h => (greedy_min hw h).trans_lt (choose_lt hw ht)⟩
  simpa only [greedy_spent] using choose_min hw ht h

theorem choose_optimal {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    {j : Fin n → ℕ} (hj : (∑ i, j i) ≤ ∑ i, choose w τ i) :
    cost w (choose w τ) ≤ cost w j := by
  have h := greedy_min hw hj
  rw [choose_greedy hw ht] at h
  exact h

theorem choose_zero {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ) :
    choose w τ = 0 ↔ (∑ i, w i) < τ := by
  constructor
  · intro h
    simpa [h,cost] using choose_lt hw ht
  · intro h
    have hj := choose_min hw ht (j := 0) (by simpa [cost] using h)
    have he : (∑ i, choose w τ i) = 0 := Nat.eq_zero_of_le_zero (by simpa using hj)
    rw [← choose_greedy hw ht,he,greedy_zero]

end Kasumi.Quadrature.Allocation

#print axioms Kasumi.Quadrature.Allocation.uniform_lt
#print axioms Kasumi.Quadrature.Allocation.finish_spec
#print axioms Kasumi.Quadrature.Allocation.choose_spec
#print axioms Kasumi.Quadrature.Allocation.choose_lt
#print axioms Kasumi.Quadrature.Allocation.choose_min
#print axioms Kasumi.Quadrature.Allocation.choose_greedy
#print axioms Kasumi.Quadrature.Allocation.choose_le
#print axioms Kasumi.Quadrature.Allocation.choose_bracket
#print axioms Kasumi.Quadrature.Allocation.choose_iff
#print axioms Kasumi.Quadrature.Allocation.greedy_lt_iff
#print axioms Kasumi.Quadrature.Allocation.choose_optimal
#print axioms Kasumi.Quadrature.Allocation.choose_zero
