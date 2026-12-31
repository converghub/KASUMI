import quad_allocate_price

/-! A whole level of the greedy sequence can be obtained directly by
thresholding. Neighboring dyadic levels differ by at most one bit per
component. This removes the dependence of the number of greedy scans
on the requested precision and the dynamic range of the weights. -/

namespace Kasumi.Quadrature.Allocation
open Numeric

variable {n : ℕ}

def level (w : Fin n → ℚ) (τ : ℚ) (k : ℕ) (i : Fin n) :=
  strictBitCount (w i) (τ / 2^k)

theorem level_iff {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    (k : ℕ) (j : Fin n → ℕ) (i : Fin n) :
    level w τ k i ≤ j i ↔ term w j i < τ / 2^k :=
  strictBitCount_iff (hw i) (by positivity) _

theorem level_term {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    (k : ℕ) (i : Fin n) :
    term w (level w τ k) i < τ / 2^k :=
  (level_iff hw ht _ _ i).mp le_rfl

theorem level_zero_le {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    {j : Fin n → ℕ} (hj : cost w j < τ) : level w τ 0 ≤ j := by
  intro i
  rw [level_iff hw ht 0 j i,pow_zero,div_one]
  exact (term_le_cost hw j i).trans_lt hj

theorem level_increment {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    (k : ℕ) (i : Fin n) :
    level w τ k i ≤ level w τ (k+1) i ∧ level w τ (k+1) i ≤ level w τ k i + 1 := by
  constructor
  · rw [level_iff hw ht k (level w τ (k+1)) i]
    exact (level_term hw ht (k+1) i).trans_le (loss_anti ht.le k.le_succ)
  · rw [level,strictBitCount_iff (hw i) (by positivity),loss_half,loss_half]
    exact div_lt_div_of_pos_right (level_term hw ht k i) (by norm_num)

theorem level_budget {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    (k : ℕ) :
    (∑ i, level w τ (k+1) i) ≤ (∑ i, level w τ k i) + n := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (level_increment hw ht k i).2)
  simpa [Finset.sum_add_distrib] using h

/-- Largest tested level for which the aggregate still misses the
strict tolerance, with zero as the fallback when every level passes. -/
def index (w : Fin n → ℚ) (τ : ℚ) :=
  Nat.findGreatest (fun k => τ ≤ cost w (level w τ k)) (halves n)

theorem index_le (w : Fin n → ℚ) (τ : ℚ) : index w τ ≤ halves n :=
  Nat.findGreatest_le _

variable [NeZero n]

theorem level_limit {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    {k : ℕ} (hk : halves n ≤ k) : cost w (level w τ k) < τ := by
  have h : (n : ℚ) ≤ 2^k := by exact_mod_cast (halves_iff n k).mp hk
  calc
    cost w (level w τ k) < ∑ _i : Fin n, τ / 2^k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => level_term hw ht k i)
    _ = (n:ℚ) * (τ / 2^k) := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ 2^k * (τ / 2^k) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = τ := mul_div_cancel₀ _ (by positivity)

theorem level_prefix {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    (k : ℕ) {s : ℕ} (hs : s ≤ ∑ i, level w τ k i) :
    greedy w s ≤ level w τ k := by
  induction s with
  | zero => rw [greedy_zero]; exact fun _ => Nat.zero_le _
  | succ s ih =>
    have h := ih (by omega)
    have hlt : (∑ i, greedy w s i) < (∑ i, level w τ k i) := by
      rw [greedy_spent]
      exact hs
    obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt hlt
    have hp : greedy w s (pick w (greedy w s)) < level w τ k (pick w (greedy w s)) := by
      rw [← not_le,level_iff hw ht k (greedy w s)]
      exact not_lt.mpr ((not_lt.mp (mt (level_iff hw ht k (greedy w s) i).mpr
        (not_le.mpr hi))).trans (pick_max w (greedy w s) i))
    intro l
    rw [greedy_succ,step]
    by_cases e : l = pick w (greedy w s)
    · rw [e,inc_same]
      exact hp
    rw [inc_other _ e]
    exact h l

theorem level_eq {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    (k : ℕ) : greedy w (∑ i, level w τ k i) = level w τ k := by
  have h := level_prefix hw ht k le_rfl
  exact funext (fun i => (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => h i)).mp (greedy_spent w _) i (Finset.mem_univ i))

theorem index_lower {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ)
    {j : Fin n → ℕ} (hj : cost w j < τ) :
    (∑ i, level w τ (index w τ) i) ≤ ∑ i, j i := by
  by_cases h : index w τ = 0
  · rw [h]
    exact Finset.sum_le_sum fun i _ => level_zero_le hw ht hj i
  have e : τ ≤ cost w (level w τ (index w τ)) :=
    Nat.findGreatest_of_ne_zero (P := fun k => τ ≤ cost w (level w τ k)) rfl h
  by_contra he
  have hg := greedy_min hw (not_le.mp he).le
  rw [level_eq hw ht] at hg
  exact not_lt.mpr e (hg.trans_lt hj)

theorem index_upper {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {τ : ℚ} (ht : 0 < τ) :
    cost w (level w τ (index w τ+1)) < τ := by
  by_cases h : index w τ+1 ≤ halves n
  · exact lt_of_not_ge (Nat.findGreatest_is_greatest
      (P := fun k => τ ≤ cost w (level w τ k)) (Nat.lt_succ_self (index w τ)) h)
  exact level_limit hw ht (not_le.mp h).le

end Kasumi.Quadrature.Allocation

#print axioms Kasumi.Quadrature.Allocation.level_iff
#print axioms Kasumi.Quadrature.Allocation.level_term
#print axioms Kasumi.Quadrature.Allocation.level_zero_le
#print axioms Kasumi.Quadrature.Allocation.level_increment
#print axioms Kasumi.Quadrature.Allocation.level_budget
#print axioms Kasumi.Quadrature.Allocation.index_le
#print axioms Kasumi.Quadrature.Allocation.level_limit
#print axioms Kasumi.Quadrature.Allocation.level_prefix
#print axioms Kasumi.Quadrature.Allocation.level_eq
#print axioms Kasumi.Quadrature.Allocation.index_lower
#print axioms Kasumi.Quadrature.Allocation.index_upper
