import quad_allocate_greedy

/-! A supporting price converts one-bit exchange inequalities to global
optimality at a fixed total budget. The converse gives a local certificate. -/

namespace Kasumi.Quadrature.Allocation

variable {n : ℕ}

theorem scalar_bound {x p : ℚ} (hx : 0 ≤ x) {a : ℕ}
    (hu : x / 2^a ≤ 2*p) (hl : 0 < a → p ≤ x / 2^a) (b : ℕ) :
    x / 2^a + p*a ≤ x / 2^b + p*b := by
  rcases le_total a b with h|h
  · induction b,h using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      have e := loss_anti hx hb
      rw [Nat.cast_succ,loss_half]
      linarith
  · refine Nat.decreasingInduction
      (motive := fun b _ => x / 2^a + p*a ≤ x / 2^b + p*b) ?_ le_rfl h
    intro i hi ih
    have e := loss_anti hx (show i+1 ≤ a from hi)
    have e' := hl (by omega)
    rw [loss_half] at e
    rw [Nat.cast_succ,loss_half] at ih
    linarith

theorem supporting {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {j : Fin n → ℕ}
    {p : ℚ} (hu : ∀ i, term w j i ≤ 2*p) (hl : ∀ i, 0 < j i → p ≤ term w j i)
    (v : Fin n → ℕ) :
    cost w j + p*↑(∑ i, j i) ≤ cost w v + p*↑(∑ i, v i) := by
  rw [cost,cost,Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => scalar_bound (hw i) (hu i) (hl i) (v i))

def dec (j : Fin n → ℕ) (i : Fin n) := Function.update j i (j i - 1)

theorem dec_inc {j : Fin n → ℕ} {i : Fin n} (hi : 0 < j i) :
    inc (dec j i) i = j := by
  rw [inc,dec,Function.update_self,Nat.sub_add_cancel hi,
    Function.update_idem,Function.update_eq_self]

theorem dec_sum {j : Fin n → ℕ} {i : Fin n} (hi : 0 < j i) :
    (∑ h, dec j i h) + 1 = ∑ h, j h := by
  rw [← inc_sum,dec_inc hi]

theorem dec_cost (w : Fin n → ℚ) {j : Fin n → ℕ} {i : Fin n} (hi : 0 < j i) :
    cost w (dec j i) = cost w j + term w j i := by
  have e := inc_cost w (dec j i) i
  have f := inc_term w (dec j i) i
  rw [dec_inc hi] at e f
  exact (sub_eq_iff_eq_add.mp e.symm).trans (by rw [f])

theorem transfer (w : Fin n → ℚ) {j : Fin n → ℕ} {i h : Fin n}
    (hi : 0 < j i) (hne : h ≠ i) :
    (∑ a, inc (dec j i) h a) = (∑ a, j a) ∧
    cost w (inc (dec j i) h) = cost w j + term w j i - term w j h / 2 := by
  have he : term w (dec j i) h = term w j h := by
    rw [term,term,dec,Function.update_of_ne hne]
  rw [inc_sum,inc_cost,dec_sum hi,dec_cost w hi,he]
  exact ⟨rfl,rfl⟩

theorem necessary {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {j : Fin n → ℕ}
    (hm : ∀ v, (∑ i, v i) = (∑ i, j i) → cost w j ≤ cost w v) : Balanced w j := by
  intro i hi h
  by_cases e : h = i
  · rw [e]
    linarith [term_nonneg hw j i]
  obtain ⟨hs,hc⟩ := transfer w hi e
  have h₀ := hm _ hs
  rw [hc] at h₀
  linarith

variable [NeZero n]

/-- The saving available to the next greedy step. -/
def price (w : Fin n → ℚ) (j : Fin n → ℕ) := term w j (pick w j) / 2

theorem price_nonneg {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) (j : Fin n → ℕ) :
    0 ≤ price w j := div_nonneg (term_nonneg hw j _) (by norm_num)

theorem price_bound {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {j : Fin n → ℕ}
    (hj : Balanced w j) (v : Fin n → ℕ) :
    cost w j + price w j * ↑(∑ i, j i) ≤ cost w v + price w j * ↑(∑ i, v i) := by
  apply supporting hw
  · intro i
    rw [price,mul_div_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0)]
    exact pick_max _ _ _
  · intro i hi
    rw [price,div_le_iff₀ (by norm_num),mul_comm]
    exact hj i hi _

theorem balanced_min {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {j : Fin n → ℕ}
    (hj : Balanced w j) {v : Fin n → ℕ} (hv : (∑ i, v i) ≤ (∑ i, j i)) :
    cost w j ≤ cost w v := by
  have he := price_bound hw hj v
  have hx := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr hv) (price_nonneg hw j)
  exact (add_le_add_iff_right _).mp (he.trans (add_le_add le_rfl hx))

theorem balanced_iff {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) (j : Fin n → ℕ) :
    Balanced w j ↔ ∀ v, (∑ i, v i) ≤ (∑ i, j i) → cost w j ≤ cost w v :=
  ⟨fun h _ hv => balanced_min hw h hv,fun h => necessary hw fun v hv => h v hv.le⟩

theorem greedy_min {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {k : ℕ} {v : Fin n → ℕ}
    (hv : (∑ i, v i) ≤ k) : cost w (greedy w k) ≤ cost w v :=
  balanced_min hw (greedy_balanced hw k) (by rwa [greedy_spent])

theorem greedy_anti {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) :
    Antitone (fun k => cost w (greedy w k)) := by
  intro k l h
  exact greedy_min hw (by rwa [greedy_spent])

theorem price_anti {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) :
    Antitone (fun k => price w (greedy w k)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [greedy_succ,price,price]
  exact div_le_div_of_nonneg_right ((step_le hw _ _).trans (pick_max _ _ _)) (by norm_num)

theorem marginal (w : Fin n → ℚ) (k : ℕ) :
    cost w (greedy w k) - cost w (greedy w (k+1)) = price w (greedy w k) := by
  rw [greedy_succ,step_cost,sub_sub_cancel,price]

end Kasumi.Quadrature.Allocation

#print axioms Kasumi.Quadrature.Allocation.scalar_bound
#print axioms Kasumi.Quadrature.Allocation.supporting
#print axioms Kasumi.Quadrature.Allocation.dec_inc
#print axioms Kasumi.Quadrature.Allocation.dec_sum
#print axioms Kasumi.Quadrature.Allocation.dec_cost
#print axioms Kasumi.Quadrature.Allocation.transfer
#print axioms Kasumi.Quadrature.Allocation.necessary
#print axioms Kasumi.Quadrature.Allocation.price_nonneg
#print axioms Kasumi.Quadrature.Allocation.price_bound
#print axioms Kasumi.Quadrature.Allocation.balanced_min
#print axioms Kasumi.Quadrature.Allocation.balanced_iff
#print axioms Kasumi.Quadrature.Allocation.greedy_min
#print axioms Kasumi.Quadrature.Allocation.greedy_anti
#print axioms Kasumi.Quadrature.Allocation.price_anti
#print axioms Kasumi.Quadrature.Allocation.marginal
