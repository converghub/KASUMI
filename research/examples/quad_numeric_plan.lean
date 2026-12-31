import quad_numeric_exp

/-! Choose a common shift and Taylor length for a grid. We minimize
one unit per Horner stage and one per squaring subject to the finite
tail test. This cost measures stages only, independently of bit complexity. -/

namespace Kasumi.Quadrature.Numeric

def ceilRatio (n m : ℕ) := (n + m - 1) / m

theorem ceilRatio_iff (n m k : ℕ) (hm : 0 < m) :
    ceilRatio n m ≤ k ↔ n ≤ m*k := by
  rw [ceilRatio,Nat.div_le_iff_le_mul_add_pred hm]
  omega

/-- Fewest extra halvings for n terms, using f = n! when evaluating this formula. -/
def extra (d n f : ℕ) :=
  ceilRatio (halves (ceilRatio ((n+1)*2^d) (f*n))) (n-1)

theorem sufficient_reduced (d t : ℕ) {n : ℕ} (h : 1 ≤ n) :
    sufficient (d+t) t n ↔ (n+1)*2^d ≤ n.factorial*n*2^((n-1)*t) := by
  have he : t*n = (n-1)*t+t := by
    conv_lhs => rw [← Nat.sub_add_cancel h]
    ring
  rw [sufficient,pow_add,he,pow_add,mul_assoc (n+1) (2^d) (2^t) |>.symm]
  rw [show 2^((n-1)*t)*2^t*(n.factorial*n) = n.factorial*n*2^((n-1)*t)*2^t by ring]
  exact Nat.mul_le_mul_right_iff (by positivity)

theorem extra_iff (d t : ℕ) {n : ℕ} (h : 2 ≤ n) :
    extra d n n.factorial ≤ t ↔ sufficient (d+t) t n := by
  rw [extra,ceilRatio_iff _ _ _ (by omega),halves_iff,ceilRatio_iff _ _ _ (by positivity),
    sufficient_reduced d t (by omega)]

theorem term_floor (d t : ℕ) {n : ℕ} (hn : 0 < n) (h : sufficient (d+t) t n) :
    2 ≤ n := by
  by_contra hh
  obtain rfl : n = 1 := by omega
  rw [sufficient_reduced d t hn] at h
  norm_num at h
  have hz : 0 < 2^d := by positivity
  omega

/-- Plans store the term count first and the added squarings second. -/
abbrev Choice := ℕ × ℕ

def stages (p : Choice) := p.1 + p.2

def candidate (d n f : ℕ) : Choice := (n, extra d n f)

def dominates (a b : Choice) :=
  stages a < stages b ∨ stages a = stages b ∧ a.2 ≤ b.2

def offer (a b : Choice) :=
  if stages b < stages a ∨ stages b = stages a ∧ b.2 ≤ a.2 then b else a

theorem dominates_trans {a b c : Choice} (hab : dominates a b) (hbc : dominates b c) :
    dominates a c := by
  unfold dominates at *
  omega

def search (d : ℕ) : ℕ → ℕ × Choice
  | 0 => (2, candidate d 2 2)
  | k+1 =>
    let r := search d k
    let m := k+3
    let f := m*r.1
    (f, offer r.2 (candidate d m f))

def feasible (d : ℕ) (p : Choice) := 0 < p.1 ∧ sufficient (d+p.2) p.2 p.1

theorem candidate_spec (d : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    feasible d (candidate d n n.factorial) :=
  ⟨by simpa [candidate] using (show 0 < n by omega), (extra_iff d _ hn).mp le_rfl⟩

theorem candidate_le (d t : ℕ) {n : ℕ} (hn : 0 < n) (h : sufficient (d+t) t n) :
    dominates (candidate d n n.factorial) (n,t) := by
  have hx := (extra_iff d t (term_floor d t hn h)).mpr h
  dsimp [candidate,dominates,stages]
  omega

theorem offer_spec (d : ℕ) {a b : Choice} (ha : feasible d a) (hb : feasible d b) :
    feasible d (offer a b) ∧ dominates (offer a b) a ∧ dominates (offer a b) b := by
  unfold offer dominates
  split
  · rename_i h
    exact ⟨hb, h, by omega⟩
  · exact ⟨ha, by omega, by omega⟩

theorem search_spec (d k : ℕ) :
    (search d k).1 = (k+2).factorial ∧ feasible d (search d k).2 ∧
    ∀ n t : ℕ, n ≤ k+2 → 0 < n → sufficient (d+t) t n →
      dominates (search d k).2 (n,t) := by
  induction k with
  | zero =>
    refine ⟨rfl, candidate_spec d (n:=2) le_rfl, ?_⟩
    intro n t hm hn h
    have hu := term_floor d t hn h
    obtain rfl : n = 2 := by omega
    exact candidate_le d t hn h
  | succ k ih =>
    obtain ⟨hf,hp,hmin⟩ := ih
    have hx := candidate_spec d (n:=k+3) (by omega)
    obtain ⟨ha,hb,hc⟩ := offer_spec d hp hx
    have eq : search d (k+1) =
        ((k+3).factorial,offer (search d k).2 (candidate d (k+3) (k+3).factorial)) := by
      rw [search]
      rw [hf,Nat.factorial_succ (k+2)]
    rw [eq]
    refine ⟨rfl,ha,?_⟩
    intro n t hm hn h
    by_cases he : n ≤ k+2
    · exact dominates_trans hb (hmin n t he hn h)
    obtain rfl : n = k+3 := by omega
    exact dominates_trans hc (candidate_le d t hn h)

/-- All larger counts cost at least as much as the plan without any
extra squaring. A finite one-dimensional search therefore suffices. -/
def winner (d : ℕ) := (search d (degree d 0 - 2)).2

theorem winner_spec (d : ℕ) :
    feasible d (winner d) ∧ ∀ n t : ℕ, 0 < n → sufficient (d+t) t n →
      dominates (winner d) (n,t) := by
  obtain ⟨_,hp,hmin⟩ := search_spec d (degree d 0-2)
  refine ⟨hp,?_⟩
  intro n t hn h
  by_cases hsize : n ≤ degree d 0
  · exact hmin n t (by omega) hn h
  have hbase := degree_spec d 0
  have he := hmin _ 0 (by omega : degree d 0 ≤ degree d 0-2+2) hbase.1 hbase.2.2
  refine dominates_trans he ?_
  left
  dsimp [stages]
  omega

theorem winner_degree (d : ℕ) :
    (winner d).1 = degree (d+(winner d).2) (winner d).2 := by
  obtain ⟨⟨hp,h⟩,hmin⟩ := winner_spec d
  refine le_antisymm ?_ (degree_le hp h)
  have hd := degree_spec (d+(winner d).2) (winner d).2
  have hh := hmin _ _ hd.1 hd.2.2
  dsimp [dominates,stages] at hh
  omega

theorem winner_iff (d z : ℕ) :
    stages (winner d) ≤ z ↔
      ∃ n t : ℕ, 0 < n ∧ sufficient (d+t) t n ∧ n+t ≤ z := by
  obtain ⟨⟨hp,h⟩,hmin⟩ := winner_spec d
  refine ⟨fun hz => ⟨_,_,hp,h,hz⟩, ?_⟩
  rintro ⟨n,t,hn,ht,he⟩
  have hh := hmin n t hn ht
  dsimp [dominates,stages] at hh ⊢
  omega

end Kasumi.Quadrature.Numeric

#print axioms Kasumi.Quadrature.Numeric.ceilRatio_iff
#print axioms Kasumi.Quadrature.Numeric.sufficient_reduced
#print axioms Kasumi.Quadrature.Numeric.extra_iff
#print axioms Kasumi.Quadrature.Numeric.term_floor
#print axioms Kasumi.Quadrature.Numeric.dominates_trans
#print axioms Kasumi.Quadrature.Numeric.candidate_spec
#print axioms Kasumi.Quadrature.Numeric.candidate_le
#print axioms Kasumi.Quadrature.Numeric.offer_spec
#print axioms Kasumi.Quadrature.Numeric.search_spec
#print axioms Kasumi.Quadrature.Numeric.winner_spec
#print axioms Kasumi.Quadrature.Numeric.winner_degree
#print axioms Kasumi.Quadrature.Numeric.winner_iff
