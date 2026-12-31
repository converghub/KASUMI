import quad_numeric

/-! Discrete water filling with nonnegative rational weights. A balanced
allocation has a common supporting price, certifying global optimality. -/

namespace Kasumi.Quadrature.Allocation

variable {n : ℕ}

def term (w : Fin n → ℚ) (j : Fin n → ℕ) (i : Fin n) := w i / 2^(j i)

def cost (w : Fin n → ℚ) (j : Fin n → ℕ) := ∑ i, w i / 2^(j i)

/-- At any occupied component the saving on removing its last bit
has magnitude at least the best available saving on adding a bit. -/
def Balanced (w : Fin n → ℚ) (j : Fin n → ℕ) : Prop :=
  ∀ i, 0 < j i → ∀ h, term w j h ≤ 2*term w j i

theorem term_nonneg {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) (j : Fin n → ℕ) (i : Fin n) :
    0 ≤ term w j i := div_nonneg (hw i) (by positivity)

theorem term_le_cost {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) (j : Fin n → ℕ) (i : Fin n) :
    term w j i ≤ cost w j :=
  Finset.single_le_sum (f := term w j) (fun h _ => term_nonneg hw j h) (Finset.mem_univ i)

theorem loss_anti {x : ℚ} (hx : 0 ≤ x) {a b : ℕ} (h : a ≤ b) :
    x / 2^b ≤ x / 2^a :=
  div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem loss_half (x : ℚ) (k : ℕ) : x / 2^(k+1) = x / 2^k / 2 := by
  rw [pow_succ,div_div]

def inc (j : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update j i (j i + 1)

theorem inc_same (j : Fin n → ℕ) (i : Fin n) :
    inc j i i = j i + 1 := by rw [inc,Function.update_self]

theorem inc_other (j : Fin n → ℕ) {i h : Fin n} (hne : h ≠ i) :
    inc j i h = j h := by rw [inc,Function.update_of_ne hne]

theorem inc_sum (j : Fin n → ℕ) (i : Fin n) :
    (∑ h, inc j i h) = (∑ h, j h) + 1 := by
  have h := Finset.mem_univ i
  rw [inc,Finset.sum_update_of_mem h,Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ j h]
  omega

theorem inc_term (w : Fin n → ℚ) (j : Fin n → ℕ) (i : Fin n) :
    term w (inc j i) i = term w j i / 2 := by
  rw [term,term,inc_same,loss_half]

theorem inc_cost (w : Fin n → ℚ) (j : Fin n → ℕ) (i : Fin n) :
    cost w (inc j i) = cost w j - term w j i / 2 := by
  have h := Finset.mem_univ i
  have ha : ∀ l ∈ Finset.univ.erase i, term w (inc j i) l = term w j l := by
    intro l hl
    rw [term,term,inc_other j (Finset.mem_erase.mp hl).1]
  change (∑ l, term w (inc j i) l) = (∑ l, term w j l) - _
  rw [← Finset.add_sum_erase _ (term w (inc j i)) h,← Finset.add_sum_erase _ (term w j) h,
    Finset.sum_congr rfl ha,inc_term]
  ring

theorem materialize (j : Fin n → ℕ) : (Vector.ofFn j).get = j := by
  funext i
  exact Vector.getElem_ofFn (f := j) i.isLt

variable [NeZero n]

/-- The first index in increasing order among the largest remaining terms. -/
def pick (w : Fin n → ℚ) (j : Fin n → ℕ) : Fin n :=
  ((List.finRange n).argmax (term w j)).getD 0

theorem pick_some (w : Fin n → ℚ) (j : Fin n → ℕ) :
    (List.finRange n).argmax (term w j) = some (pick w j) := by
  unfold pick
  cases h : (List.finRange n).argmax (term w j) with
  | none =>
    have he := List.argmax_eq_none.mp h
    have hm := List.mem_finRange (0 : Fin n)
    rw [he] at hm
    exact False.elim (List.not_mem_nil hm)
  | some i => rfl

theorem pick_max (w : Fin n → ℚ) (j : Fin n → ℕ) (i : Fin n) :
    term w j i ≤ term w j (pick w j) :=
  (List.argmax_eq_some_iff.mp (pick_some w j)).2.1 i (List.mem_finRange i)

theorem pick_first (w : Fin n → ℚ) (j : Fin n → ℕ) (i : Fin n)
    (hi : term w j (pick w j) ≤ term w j i) :
    pick w j ≤ i := by
  have h := (List.argmax_eq_some_iff.mp (pick_some w j)).2.2 i (List.mem_finRange i) hi
  rw [List.idxOf_finRange,List.idxOf_finRange] at h
  exact h

def step (w : Fin n → ℚ) (j : Fin n → ℕ) := inc j (pick w j)

/-- Keep the recursive state in a vector so computing one coordinate
of a step never recomputes the previous steps. -/
def advance (w : Fin n → ℚ) (v : Vector ℕ n) : Vector ℕ n :=
  let i := pick w v.get
  v.set i.val (v.get i + 1) i.isLt

theorem advance_eq (w : Fin n → ℚ) (v : Vector ℕ n) :
    (advance w v).get = step w v.get := by
  let i := pick w v.get
  funext h
  change (v.set i.val (v.get i + 1) i.isLt)[h.val] = inc v.get i h
  rw [Vector.getElem_set]
  by_cases e : h = i
  · rw [e,inc_same,if_pos rfl]
  rw [inc_other _ e,if_neg (fun a => e (Fin.ext a.symm))]
  rfl

def walk (w : Fin n → ℚ) : ℕ → Vector ℕ n → Vector ℕ n
  | 0,v => v
  | k+1,v => walk w k (advance w v)

theorem walk_succ (w : Fin n → ℚ) (k : ℕ) (v : Vector ℕ n) :
    walk w (k+1) v = advance w (walk w k v) := by
  induction k generalizing v with
  | zero => rw [walk,walk,walk]
  | succ k ih =>
    rw [walk,ih]
    rfl

def greedy (w : Fin n → ℚ) (k : ℕ) := (walk w k (Vector.ofFn 0)).get

theorem greedy_zero (w : Fin n → ℚ) :
    greedy w 0 = 0 := by rw [greedy,walk,materialize]

theorem greedy_succ (w : Fin n → ℚ) (k : ℕ) :
    greedy w (k+1) = step w (greedy w k) := by rw [greedy,walk_succ,advance_eq,greedy]

theorem step_sum (w : Fin n → ℚ) (j : Fin n → ℕ) :
    (∑ h, step w j h) = (∑ h, j h) + 1 := inc_sum _ _

theorem step_cost (w : Fin n → ℚ) (j : Fin n → ℕ) :
    cost w (step w j) = cost w j - term w j (pick w j) / 2 := inc_cost _ _ _

theorem step_le {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) (j : Fin n → ℕ) (h : Fin n) :
    term w (step w j) h ≤ term w j h := by
  apply loss_anti (hw h)
  unfold step
  by_cases hh : h = pick w j
  · rw [hh,inc_same]
    omega
  rw [inc_other j hh]

theorem step_balanced {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) {j : Fin n → ℕ}
    (hj : Balanced w j) : Balanced w (step w j) := by
  intro i hi h
  refine (step_le hw j h).trans ?_
  by_cases he : i = pick w j
  · rw [he,step,inc_term,mul_div_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0)]
    exact pick_max _ _ _
  have heq : step w j i = j i := inc_other j he
  rw [heq] at hi
  rw [term,term,heq]
  exact hj i hi h

theorem greedy_spent (w : Fin n → ℚ) (k : ℕ) :
    (∑ i, greedy w k i) = k := by
  induction k with
  | zero => simp [greedy_zero]
  | succ k ih => rw [greedy_succ,step_sum,ih]

theorem greedy_balanced {w : Fin n → ℚ} (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    Balanced w (greedy w k) := by
  induction k with
  | zero => simp [greedy_zero,Balanced]
  | succ k ih => rw [greedy_succ]; exact step_balanced hw ih

end Kasumi.Quadrature.Allocation

#print axioms Kasumi.Quadrature.Allocation.term_nonneg
#print axioms Kasumi.Quadrature.Allocation.term_le_cost
#print axioms Kasumi.Quadrature.Allocation.loss_anti
#print axioms Kasumi.Quadrature.Allocation.loss_half
#print axioms Kasumi.Quadrature.Allocation.inc_same
#print axioms Kasumi.Quadrature.Allocation.inc_other
#print axioms Kasumi.Quadrature.Allocation.inc_sum
#print axioms Kasumi.Quadrature.Allocation.inc_term
#print axioms Kasumi.Quadrature.Allocation.inc_cost
#print axioms Kasumi.Quadrature.Allocation.materialize
#print axioms Kasumi.Quadrature.Allocation.pick_some
#print axioms Kasumi.Quadrature.Allocation.pick_max
#print axioms Kasumi.Quadrature.Allocation.pick_first
#print axioms Kasumi.Quadrature.Allocation.advance_eq
#print axioms Kasumi.Quadrature.Allocation.walk_succ
#print axioms Kasumi.Quadrature.Allocation.greedy_zero
#print axioms Kasumi.Quadrature.Allocation.greedy_succ
#print axioms Kasumi.Quadrature.Allocation.step_sum
#print axioms Kasumi.Quadrature.Allocation.step_cost
#print axioms Kasumi.Quadrature.Allocation.step_le
#print axioms Kasumi.Quadrature.Allocation.step_balanced
#print axioms Kasumi.Quadrature.Allocation.greedy_spent
#print axioms Kasumi.Quadrature.Allocation.greedy_balanced
