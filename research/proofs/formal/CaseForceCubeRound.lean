import CaseForceIEEEDirected

/-! Exact binary64 subtraction on a common integer lattice. Each archived
word supplies a candidate significand and exponent. The checker verifies
alignment and the nearest-value conditions on that lattice, including both
neighbors, parity and larger magnitude in the midpoint case. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.CaseForce.Binary64

def unitL : ℤ := 10080 * 2^192
def scale : ℤ := unitL * 2^53
def decode (z : ℤ) : ℝ := (z:ℝ) / (scale:ℝ)

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale,unitL]

theorem decode_inj : Function.Injective decode := by
  intro a b he
  exact Int.cast_injective (α:=ℝ) ((div_left_inj' scale_pos.ne').mp he)

theorem decode_sub (a b : ℤ) : decode (a-b) = decode a - decode b := by
  rw [decode,Int.cast_sub,sub_div]
  rfl

structure Word where
  m : ℤ
  n : ℕ
  deriving Inhabited

def Word.units (w : Word) : ℤ := w.m * (scale / 2^w.n)

def fits (w : Word) : Bool :=
  decide (|w.m| < 2^53 ∧ w.n ≤ 1074 ∧ w.units * 2^w.n = w.m * scale)

theorem grid_word {w : Word} (h : fits w = true) :
    decode w.units * 2^w.n = (w.m:ℝ) := by
  simp only [fits,decide_eq_true_eq] at h
  rw [decode,div_mul_eq_mul_div,div_eq_iff scale_pos.ne']
  exact_mod_cast h.2.2

theorem finite_word {w : Word} (h : fits w = true) : FiniteValue (decode w.units) := by
  have eq := grid_word h
  simp only [fits,decide_eq_true_eq] at h
  refine ⟨w.m,-(w.n:ℤ),h.1,by omega,by omega,?_⟩
  rw [zpow_neg,zpow_natCast,←div_eq_mul_inv,eq_div_iff (by positivity)]
  exact eq

theorem even_word {w : Word} (h : fits w = true) (large : 2^52 ≤ |w.m|)
    (even : w.m % 2 = 0) : EvenValue (decode w.units) := by
  have eq := grid_word h
  simp only [fits,decide_eq_true_eq] at h
  refine ⟨w.m,-(w.n:ℤ),Int.even_iff.mpr even,h.1,by omega,by omega,.inl large,?_⟩
  rw [zpow_neg,zpow_natCast,←div_eq_mul_inv,eq_div_iff (by positivity)]
  exact eq

theorem odd_word {w : Word} (h : fits w = true) (large : 2^52 ≤ |w.m|)
    (odd : w.m % 2 ≠ 0) : ¬EvenValue (decode w.units) := by
  intro he
  have half : (2:ℝ)^52 ≤ |decode w.units| * 2^w.n := by
    rw [←abs_of_pos (show (0:ℝ) < 2^w.n by positivity),←abs_mul,grid_word h]
    exact_mod_cast large
  obtain ⟨m,hm,hme⟩ := grid_even he half
  have eq : w.m = m := Int.cast_injective (α:=ℝ) ((grid_word h).symm.trans hm)
  exact odd (Int.even_iff.mp (eq.symm ▸ hme))

/-- Ties go to the nearest representable value of greater magnitude. -/
def RoundAway (x y : ℝ) : Prop :=
  Nearest x y ∧ ∀ z : ℝ, Nearest x z → z ≠ y → |z| < |y|

theorem away_unique {x y z : ℝ} (h : RoundAway x y) (k : RoundAway x z) : z = y := by
  by_contra hne
  exact lt_asymm (h.2 z k.1 hne) (k.2 y h.1 (Ne.symm hne))

theorem strict_only {x y z : ℝ} (h : StrictRN x y) (hz : Nearest x z) : z = y := by
  by_contra hne
  exact (not_lt.mpr (hz.2 _ h.1)) (h.2 z hz.1 hne)

theorem strict_away {x y : ℝ} (h : StrictRN x y) : RoundAway x y :=
  ⟨(strict_nearest h).1,fun _ hz hn => (hn (strict_only h hz)).elim⟩

theorem tie_away {x y t : ℝ} (h : Tie x y t) (a : Bool)
    (mag : if a then |y| < |t| else |t| < |y|) :
    RoundAway x (if a then t else y) := by
  split_ifs at mag ⊢
  · refine ⟨(h.2.1 _).mpr (.inr rfl),fun z hz hn => ?_⟩
    rw [((h.2.1 _).mp hz).resolve_right hn]
    exact mag
  · refine ⟨(h.2.1 _).mpr (.inl rfl),fun z hz hn => ?_⟩
    rw [((h.2.1 _).mp hz).resolve_left hn]
    exact mag

structure Row where
  raw : Word
  stored : Word
  lift : Word
  deriving Inhabited

def Row.x (r : Row) := r.stored.units - r.raw.units

/-- The opposite grid neighbor. Only used at a verified inexact row. -/
def Row.alt (r : Row) : Word :=
  ⟨if r.lift.units < r.x then r.lift.m+1 else r.lift.m-1, r.lift.n⟩

def Row.pick (r : Row) (a : Bool) := if a then r.alt.units else r.lift.units

def testRow (r : Row) (mid away : Bool) : Bool :=
  let w := r.lift
  let t := r.alt
  let gap := |r.x - w.units| * 2^w.n
  fits r.raw && fits r.stored && fits w &&
    decide (2^52 * scale + gap ≤ |r.x| * 2^w.n) &&
    if mid then
      fits t && decide (2 * gap ≤ scale ∧ 2^52 ≤ |w.m| ∧ 2^52 ≤ |t.m| ∧
        w.m % 2 = 0 ∧ t.m % 2 ≠ 0 ∧ t.units = 2*r.x - w.units ∧
        if away then |w.units| < |t.units| else |t.units| < |w.units|)
    else decide (2 * gap < scale ∧ away = false)

structure RowFacts (r : Row) (mid away : Bool) : Prop where
  raw : FiniteValue (decode r.raw.units)
  stored : FiniteValue (decode r.stored.units)
  toEven : RoundEven (decode r.x) (decode r.lift.units)
  toAway : RoundAway (decode r.x) (decode (r.pick away))
  tie : mid = true → Tie (decode r.x) (decode r.lift.units) (decode r.alt.units)
  strict : mid = false → StrictRN (decode r.x) (decode r.lift.units)

theorem grid_safe {x y : ℤ} {n : ℕ}
    (h : 2^52 * scale + |x-y| * 2^n ≤ |x| * 2^n) :
    (2:ℝ)^52 + |decode x - decode y| * 2^n ≤ |decode x| * 2^n := by
  rw [←decode_sub,decode,decode,abs_div,abs_div,abs_of_pos scale_pos,
    div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ scale_pos,add_mul,
    div_mul_cancel₀ _ scale_pos.ne']
  exact_mod_cast h

theorem grid_distance (x y : ℤ) (n : ℕ) :
    2 * |decode x - decode y| * 2^n = ((2 * (|x-y| * 2^n) : ℤ) : ℝ) / (scale:ℝ) := by
  rw [←decode_sub,decode,abs_div,abs_of_pos scale_pos]
  push_cast
  ring

theorem grid_mag {x y : ℤ} (h : |x| < |y|) : |decode x| < |decode y| := by
  rw [decode,decode,abs_div,abs_div,abs_of_pos scale_pos,div_lt_div_iff_of_pos_right scale_pos]
  exact_mod_cast h

theorem accept_row {r : Row} {mid away : Bool} (h : testRow r mid away = true) :
    RowFacts r mid away := by
  simp only [testRow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hx,hy⟩,hw⟩,safe⟩,h⟩ := h
  have aligned : ∃ m : ℤ, decode r.lift.units * 2^r.lift.n = m := ⟨_,grid_word hw⟩
  cases mid
  · simp only [Bool.false_eq_true,if_false,decide_eq_true_eq] at h
    have strict := nearest_grid (finite_word hw) aligned (grid_safe safe) (by
      rw [grid_distance,div_lt_one scale_pos]
      exact_mod_cast h.1)
    rw [h.2]
    exact ⟨finite_word hx,finite_word hy,strict_nearest strict,strict_away strict,
      fun he => (Bool.false_ne_true he).elim,fun _ => strict⟩
  · simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ht,hg,hl,hu,he,ho,hm,hmag⟩ := h
    have near := nearest_closed (finite_word hw) aligned (grid_safe safe) (by
      rw [grid_distance,div_le_one scale_pos]
      exact_mod_cast hg)
    have tie := midpoint_tie near (finite_word ht) (even_word hw hl he) (odd_word ht hu ho) (by
      rw [hm,decode_sub,decode,decode,decode,Int.cast_mul,Int.cast_ofNat,mul_div_assoc])
    refine ⟨finite_word hx,finite_word hy,tie_even tie,?_,fun _ => tie,
      fun hf => (Bool.false_ne_true hf.symm).elim⟩
    rw [Row.pick,apply_ite decode]
    apply tie_away tie
    split_ifs at hmag ⊢ <;> exact grid_mag hmag

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.scale_pos
#print axioms Kasumi.CaseForce.Cube.decode_inj
#print axioms Kasumi.CaseForce.Cube.decode_sub
#print axioms Kasumi.CaseForce.Cube.grid_word
#print axioms Kasumi.CaseForce.Cube.finite_word
#print axioms Kasumi.CaseForce.Cube.even_word
#print axioms Kasumi.CaseForce.Cube.odd_word
#print axioms Kasumi.CaseForce.Cube.away_unique
#print axioms Kasumi.CaseForce.Cube.strict_only
#print axioms Kasumi.CaseForce.Cube.strict_away
#print axioms Kasumi.CaseForce.Cube.tie_away
#print axioms Kasumi.CaseForce.Cube.grid_safe
#print axioms Kasumi.CaseForce.Cube.grid_distance
#print axioms Kasumi.CaseForce.Cube.grid_mag
#print axioms Kasumi.CaseForce.Cube.accept_row
