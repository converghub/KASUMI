import power_decide_index
import Mathlib.Tactic.LinearCombination

/-! Executable signed remainder sequences.

The operations on coefficient lists represent the indicated real
polynomials. After each division, the remainder is negated and
rescaled by a positive rational to limit coefficient growth. Both
recursion budgets follow from strict list length decreases. -/

namespace Kasumi.Onset.Power.Decision
open Set Filter Polynomial
open scoped Topology

/-- Rational coefficients from highest power to constant term.
Leading zeros are permitted. -/
abbrev Coeffs := List ℚ

noncomputable def poly : Coeffs → ℝ[X]
  | [] => 0
  | a::p => C (a:ℝ)*X^p.length + poly p

def weighted (w : ℚ) (p : Coeffs) := p.map (w * ·)

def subtractHead (w : ℚ) : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::p, [] => a::p
  | a::p, b::q => (a-w*b) :: subtractHead w p q

def pad (n : ℕ) (p : Coeffs) : Coeffs := List.replicate (n-p.length) 0 ++ p

def combine (w : ℚ) (p q : Coeffs) :=
  let n := max p.length q.length
  subtractHead w (pad n p) (pad n q)

def plus := combine (-1)
def minus := combine 1

def times : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::p, q => plus (weighted a q ++ List.replicate p.length 0) (times p q)

def derive : Coeffs → Coeffs
  | [] => []
  | [_] => []
  | a::b::p => ((p.length+1:ℚ)*a)::derive (b::p)

theorem poly_nil : poly [] = 0 := rfl

theorem poly_single (a : ℚ) : poly [a] = C (a:ℝ) := by simp [poly]

theorem poly_weighted (w : ℚ) (p : Coeffs) : poly (weighted w p) = C (w:ℝ)*poly p := by
  induction p with
  | nil => simp [weighted,poly]
  | cons a p ih =>
    rw [show weighted w (a::p) = w*a::weighted w p by rfl,poly,poly,ih]
    simp only [weighted,List.length_map,Rat.cast_mul,map_mul]
    ring

theorem head_length (w : ℚ) (p q : Coeffs) :
    (subtractHead w p q).length = p.length := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih => cases q <;> simp [subtractHead,ih]

theorem poly_head (w : ℚ) {p q : Coeffs} (h : q.length ≤ p.length) :
    poly (subtractHead w p q) = poly p - C (w:ℝ)*X^(p.length-q.length)*poly q := by
  induction p generalizing q with
  | nil =>
    have : q = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [this,poly,subtractHead]
  | cons a p ih =>
    cases q with
    | nil => simp [poly,subtractHead]
    | cons b q =>
      have h' : q.length ≤ p.length := Nat.le_of_succ_le_succ h
      rw [subtractHead,poly,poly,poly,head_length,ih h']
      simp only [List.length_cons,Nat.add_sub_add_right,Rat.cast_sub,Rat.cast_mul,map_sub,map_mul]
      have e : (X:ℝ[X])^(p.length-q.length)*X^q.length = X^p.length := by
        rw [← pow_add,Nat.sub_add_cancel h']
      linear_combination C (w:ℝ)*C (b:ℝ)*e

theorem poly_append (p q : Coeffs) :
    poly (p++q) = poly p * X^q.length + poly q := by
  induction p with
  | nil => simp [poly]
  | cons a p ih =>
    rw [List.cons_append,poly,List.length_append,pow_add,ih,poly]
    ring

theorem poly_zeros (n : ℕ) : poly (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,poly,ih]

theorem poly_pad (n : ℕ) (p : Coeffs) : poly (pad n p) = poly p := by
  simp [pad,poly_append,poly_zeros]

theorem pad_length {n : ℕ} {p : Coeffs} (h : p.length ≤ n) :
    (pad n p).length = n := by simp [pad,Nat.sub_add_cancel h]

theorem poly_combine (w : ℚ) (p q : Coeffs) :
    poly (combine w p q) = poly p - C (w:ℝ)*poly q := by
  have hp := pad_length (le_max_left p.length q.length)
  have hq := pad_length (le_max_right p.length q.length)
  rw [combine,poly_head w (hq.trans hp.symm).le,hq,hp,poly_pad,poly_pad]
  simp

theorem poly_plus (p q : Coeffs) : poly (plus p q) = poly p + poly q := by
  simp [plus,poly_combine]

theorem poly_minus (p q : Coeffs) : poly (minus p q) = poly p - poly q := by
  simp [minus,poly_combine]

theorem poly_times (p q : Coeffs) : poly (times p q) = poly p * poly q := by
  induction p with
  | nil => simp [times,poly]
  | cons a p ih =>
    rw [times,poly_plus,poly_append,poly_zeros,poly_weighted,List.length_replicate,ih,poly]
    ring

theorem derive_length (p : Coeffs) : (derive p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p => simp [derive,ih]

theorem poly_derive (p : Coeffs) : poly (derive p) = derivative (poly p) := by
  induction p with
  | nil => simp [derive,poly]
  | cons a p ih =>
    cases p with
    | nil => simp [derive,poly]
    | cons b p =>
      rw [derive,poly,derive_length,poly,derivative_add,derivative_mul,derivative_C,
        List.length_cons,derivative_pow_succ,derivative_X,ih]
      simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Nat.add_sub_cancel,
        map_mul]
      ring

def strip : Coeffs → Coeffs
  | [] => []
  | a::p => if a=0 then strip p else a::p

def reduceBy (b : ℚ) (q : Coeffs) : ℕ → Coeffs → Coeffs
  | 0, p => p
  | _+1, [] => []
  | n+1, a::p =>
    if q.length ≤ p.length then reduceBy b q n (subtractHead (a/b) p q) else a::p

/-- Keep the absolute value of the leading coefficient of each new
nonzero remainder at one. The sign is essential. -/
def weight : Coeffs → ℚ
  | [] => 1
  | a::_ => if a=0 then 1 else 1/|a|

def successor (p : Coeffs) (b : ℚ) (q : Coeffs) :=
  let r := strip (reduceBy b q p.length p)
  weighted (-(weight r)) r

variable {p q : Coeffs} {a b : ℚ} {n : ℕ}

theorem strip_length (p : Coeffs) : (strip p).length ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [strip]
    split
    · exact Nat.le_succ_of_le ih
    exact le_rfl

theorem strip_head (e : strip p = b::q) : b ≠ 0 := by
  induction p with
  | nil => simp [strip] at e
  | cons a p ih =>
    rw [strip] at e
    split at e
    · exact ih e
    next h => exact (List.cons.inj e).1 ▸ h

theorem poly_strip (p : Coeffs) : poly (strip p) = poly p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [strip]
    split
    next h => rw [ih,h,poly]; simp
    rfl

theorem reduction_length (b : ℚ) (q : Coeffs) (h : p.length ≤ n) :
    (reduceBy b q n p).length ≤ q.length := by
  induction n generalizing p with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [e,reduceBy]
  | succ n ih =>
    cases p with
    | nil => simp [reduceBy]
    | cons a p =>
      rw [reduceBy]
      split
      · apply ih
        rw [head_length]
        exact Nat.le_of_succ_le_succ h
      next hn => exact Nat.succ_le_iff.mpr (lt_of_not_ge hn)

theorem cancel_head (hb : b ≠ 0) (a : ℚ) (h : q.length ≤ p.length) :
    poly (subtractHead (a/b) p q) =
      poly (a::p) - C ((a/b:ℚ):ℝ)*X^(p.length-q.length)*poly (b::q) := by
  have e : (X:ℝ[X])^(p.length-q.length)*X^q.length = X^p.length := by
    rw [← pow_add,Nat.sub_add_cancel h]
  have z : C ((a/b:ℚ):ℝ)*C (b:ℝ) = C (a:ℝ) := by
    rw [← map_mul,← Rat.cast_mul,div_mul_cancel₀ _ hb]
  rw [poly_head _ h,poly,poly]
  linear_combination C ((a/b:ℚ):ℝ)*C (b:ℝ)*e + X^p.length*z

theorem quotient (hb : b ≠ 0) (q : Coeffs) (n : ℕ) (p : Coeffs) :
    ∃ k, poly (reduceBy b q n p) = poly p - k*poly (b::q) := by
  induction n generalizing p with
  | zero => exact ⟨0,by simp [reduceBy]⟩
  | succ n ih =>
    cases p with
    | nil => exact ⟨0,by simp [reduceBy]⟩
    | cons a p =>
      rw [reduceBy]
      split
      next h =>
        obtain ⟨k,e⟩ := ih (subtractHead (a/b) p q)
        refine ⟨C ((a/b:ℚ):ℝ)*X^(p.length-q.length)+k,?_⟩
        rw [e,cancel_head hb a h]
        ring
      exact ⟨0,by simp⟩

theorem weight_pos (p : Coeffs) : 0 < weight p := by
  cases p with
  | nil => exact zero_lt_one
  | cons a p =>
    rw [weight]
    split
    · exact zero_lt_one
    next h => exact one_div_pos.mpr (abs_pos.mpr h)

theorem next_length (p : Coeffs) (b : ℚ) (q : Coeffs) :
    (successor p b q).length ≤ q.length := by
  rw [successor,weighted,List.length_map]
  exact (strip_length _).trans (reduction_length _ _ le_rfl)

theorem next_formula (p : Coeffs) (hb : b ≠ 0) (q : Coeffs) :
    ∃ c : ℝ, 0 < c ∧ ∃ k, poly (successor p b q) = C c*(k*poly (b::q)-poly p) := by
  obtain ⟨k,h⟩ := quotient hb q p.length p
  refine ⟨(weight (strip (reduceBy b q p.length p)):ℝ),Rat.cast_pos.mpr (weight_pos _),k,?_⟩
  rw [successor,poly_weighted,poly_strip,h,Rat.cast_neg,map_neg]
  ring

abbrev Pairs := List (Coeffs × Coeffs)

def steps : ℕ → Coeffs → Coeffs → Pairs
  | 0, _, _ => []
  | n+1, p, q => match strip q with
    | [] => []
    | b::s => (p,b::s)::steps n (b::s) (successor p b s)

def score (sg : Coeffs → ℤ) : Pairs → ℤ
  | [] => 0
  | (p,q)::l => sg p * sg q + score sg l

noncomputable def total (l : Pairs) (t : ℝ) := score (fun p => tri ((poly p).eval t)) l

theorem steps_chain {n : ℕ} (p q : Coeffs) (h : q.length ≤ n) :
    Chain (poly p) (poly q) (total (steps n p q)) := by
  induction n generalizing p q with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst q
    exact last_chain _
  | succ n ih =>
    rw [steps,← poly_strip q]
    cases he : strip q with
    | nil => exact last_chain _
    | cons b s =>
      have z : s.length ≤ n := Nat.le_of_succ_le_succ
        ((congrArg List.length he.symm).le.trans ((strip_length _).trans h))
      obtain ⟨c,hc,k,e⟩ := next_formula p (strip_head he) s
      exact next_chain hc e (ih _ _ ((next_length p b s).trans z))

def signedPairs (p r : Coeffs) :=
  let q := times (derive p) r
  steps q.length p q

theorem signed_chain (p r : Coeffs) :
    Chain (poly p) (derivative (poly p) * poly r) (total (signedPairs p r)) := by
  rw [← poly_derive,← poly_times]
  exact steps_chain _ _ le_rfl

theorem endpoint_score {l : Filter ℝ} {sg : Coeffs → ℤ}
    (hs : ∀ p, ∀ᶠ t in l, tri ((poly p).eval t) = sg p) (s : Pairs) :
    ∀ᶠ t in l, total s t = score sg s := by
  induction s with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons k s ih =>
    obtain ⟨p,q⟩ := k
    filter_upwards [hs p,hs q,ih] with t hp hq h
    exact congrArg₂ (·+·) (congrArg₂ (·*·) hp hq) h

end Kasumi.Onset.Power.Decision

#print axioms Kasumi.Onset.Power.Decision.poly_nil
#print axioms Kasumi.Onset.Power.Decision.poly_single
#print axioms Kasumi.Onset.Power.Decision.poly_weighted
#print axioms Kasumi.Onset.Power.Decision.head_length
#print axioms Kasumi.Onset.Power.Decision.poly_head
#print axioms Kasumi.Onset.Power.Decision.poly_append
#print axioms Kasumi.Onset.Power.Decision.poly_zeros
#print axioms Kasumi.Onset.Power.Decision.poly_pad
#print axioms Kasumi.Onset.Power.Decision.pad_length
#print axioms Kasumi.Onset.Power.Decision.poly_combine
#print axioms Kasumi.Onset.Power.Decision.poly_plus
#print axioms Kasumi.Onset.Power.Decision.poly_minus
#print axioms Kasumi.Onset.Power.Decision.poly_times
#print axioms Kasumi.Onset.Power.Decision.derive_length
#print axioms Kasumi.Onset.Power.Decision.poly_derive
#print axioms Kasumi.Onset.Power.Decision.strip_length
#print axioms Kasumi.Onset.Power.Decision.strip_head
#print axioms Kasumi.Onset.Power.Decision.poly_strip
#print axioms Kasumi.Onset.Power.Decision.reduction_length
#print axioms Kasumi.Onset.Power.Decision.cancel_head
#print axioms Kasumi.Onset.Power.Decision.quotient
#print axioms Kasumi.Onset.Power.Decision.weight_pos
#print axioms Kasumi.Onset.Power.Decision.next_length
#print axioms Kasumi.Onset.Power.Decision.next_formula
#print axioms Kasumi.Onset.Power.Decision.steps_chain
#print axioms Kasumi.Onset.Power.Decision.signed_chain
#print axioms Kasumi.Onset.Power.Decision.endpoint_score
