import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Closed rational enclosures. A reversed pair has no inhabitants. Division has
both a checked interface and a direct interface with a separation proof.
Rounding to a dyadic grid is optional between exact rational operations.
-/
namespace Kasumi.Impact.Bracket

structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def Holds (A : Box) (x : ℝ) : Prop := (A.lo : ℝ) ≤ x ∧ x ≤ A.hi

def width (A : Box) : ℚ := A.hi - A.lo

def Inside (A B : Box) : Prop := B.lo ≤ A.lo ∧ A.hi ≤ B.hi

instance (A B : Box) : Decidable (Inside A B) := by unfold Inside; infer_instance

def point (q : ℚ) : Box := ⟨q, q⟩

def neg (A : Box) : Box := ⟨-A.hi, -A.lo⟩

def add (A B : Box) : Box := ⟨A.lo + B.lo, A.hi + B.hi⟩

def sub (A B : Box) : Box := ⟨A.lo - B.hi, A.hi - B.lo⟩

def mul (A B : Box) : Box :=
  ⟨min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)),
   max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))⟩

def Away (B : Box) : Prop := 0 < B.lo ∨ B.hi < 0

instance (B : Box) : Decidable (Away B) := by unfold Away; infer_instance

def inv (B : Box) (_h : Away B) : Box := ⟨B.hi⁻¹, B.lo⁻¹⟩

def div (A B : Box) (h : Away B) : Box := mul A (inv B h)

def div? (A B : Box) : Option Box := if h : Away B then some (div A B h) else none

variable {A B : Box} {x y : ℝ}

theorem point_holds (q : ℚ) : Holds (point q) q := ⟨le_rfl, le_rfl⟩

theorem widen (h : Holds A x) (hs : Inside A B) : Holds B x :=
  ⟨(Rat.cast_le.mpr hs.1).trans h.1, h.2.trans (Rat.cast_le.mpr hs.2)⟩

theorem width_nonneg (h : Holds A x) : 0 ≤ width A :=
  sub_nonneg.mpr (Rat.cast_le.mp (h.1.trans h.2))

theorem neg_holds (h : Holds A x) : Holds (neg A) (-x) := by
  simp only [Holds, neg, Rat.cast_neg]
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem add_holds (hx : Holds A x) (hy : Holds B y) : Holds (add A B) (x + y) := by
  simp only [Holds, add, Rat.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem sub_holds (hx : Holds A x) (hy : Holds B y) : Holds (sub A B) (x - y) := by
  simp only [Holds, sub, Rat.cast_sub]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem mul_between {a b t : ℝ} (h : a ≤ t ∧ t ≤ b) (k : ℝ) :
    min (a*k) (b*k) ≤ t*k ∧ t*k ≤ max (a*k) (b*k) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 hk),
           (mul_le_mul_of_nonneg_right h.2 hk).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 hk),
           (mul_le_mul_of_nonpos_right h.1 hk).trans (le_max_left _ _)⟩

theorem mul_holds (hx : Holds A x) (hy : Holds B y) : Holds (mul A B) (x * y) := by
  have hl := mul_between hy (A.lo : ℝ)
  have hu := mul_between hy (A.hi : ℝ)
  rw [mul_comm _ (A.lo : ℝ), mul_comm _ (A.lo : ℝ), mul_comm y] at hl
  rw [mul_comm _ (A.hi : ℝ), mul_comm _ (A.hi : ℝ), mul_comm y] at hu
  have h := mul_between hx y
  simp only [Holds, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨(min_le_min hl.1 hu.1).trans h.1, h.2.trans (max_le_max hl.2 hu.2)⟩

theorem away_iff (B : Box) : Away B ↔ ¬Holds B 0 := by
  simp [Away, Holds, or_iff_not_imp_left]

theorem inv_holds (hy : Holds B y) (h : Away B) : Holds (inv B h) y⁻¹ := by
  simp only [Holds, inv, Rat.cast_inv]
  rcases h with h | h
  · have hp : 0 < (B.lo : ℝ) := Rat.cast_pos.mpr h
    exact ⟨inv_anti₀ (hp.trans_le hy.1) hy.2, inv_anti₀ hp hy.1⟩
  · have hn : (B.hi : ℝ) < 0 := by exact_mod_cast h
    have hp := neg_pos.mpr hn
    have h₁ := inv_anti₀ hp (neg_le_neg hy.2)
    have h₂ := inv_anti₀ (hp.trans_le (neg_le_neg hy.2)) (neg_le_neg hy.1)
    simpa only [inv_neg, neg_le_neg_iff] using And.intro h₁ h₂

theorem div_holds (hx : Holds A x) (hy : Holds B y) (h : Away B) :
    Holds (div A B h) (x / y) := by
  rw [div_eq_mul_inv]
  exact mul_holds hx (inv_holds hy h)

theorem div_checked {C : Box} (hx : Holds A x) (hy : Holds B y) (h : div? A B = some C) :
    y ≠ 0 ∧ Holds C (x / y) := by
  unfold div? at h
  split at h
  · rename_i hs
    cases h
    exact ⟨fun e => (away_iff B).mp hs (e ▸ hy), div_holds hx hy hs⟩
  · contradiction

theorem div_rejects_zero (A B : Box) : div? A B = none ↔ Holds B 0 := by
  unfold div?
  split
  · rename_i hs
    simp [(away_iff B).mp hs]
  · rename_i hs
    simp [not_not.mp (mt (away_iff B).mpr hs)]

def scale (p : ℕ) : ℕ := 2^p

theorem scale_pos (p : ℕ) : 0 < scale p := by unfold scale; positivity

def down (p : ℕ) (q : ℚ) : ℚ :=
  (((q.num * scale p) / (q.den : ℤ) : ℤ) : ℚ) / scale p

def up (p : ℕ) (q : ℚ) : ℚ := -down p (-q)

def roundOut (p : ℕ) (A : Box) : Box := ⟨down p A.lo, up p A.hi⟩

theorem down_bounds (p : ℕ) (q : ℚ) : down p q ≤ q ∧ q < down p q + 1 / scale p := by
  have hs : 0 < (scale p : ℚ) := by exact_mod_cast scale_pos p
  have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hb : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  let t := q.num * (scale p : ℤ)
  constructor
  · calc
      down p q ≤ (q.num : ℚ) / q.den := by
        apply (div_le_div_iff₀ hs hd).mpr
        exact_mod_cast Int.ediv_mul_le t hb.ne'
      _ = q := q.num_div_den
  · calc
      q = (q.num : ℚ) / q.den := q.num_div_den.symm
      _ < down p q + 1 / scale p := by
        rw [down, ← add_div]
        apply (div_lt_div_iff₀ hd hs).mpr
        exact_mod_cast Int.lt_ediv_add_one_mul_self t hb

theorem up_bounds (p : ℕ) (q : ℚ) : q ≤ up p q ∧ up p q < q + 1 / scale p := by
  have h := down_bounds p (-q)
  unfold up
  constructor <;> linarith

theorem roundOut_holds (p : ℕ) (h : Holds A x) : Holds (roundOut p A) x :=
  widen h ⟨(down_bounds p A.lo).1, (up_bounds p A.hi).1⟩

theorem roundOut_width (p : ℕ) (A : Box) :
    width (roundOut p A) < width A + 2 / scale p := by
  have h := (down_bounds p A.lo).2
  have k := (up_bounds p A.hi).2
  unfold width roundOut
  dsimp only
  rw [show (2 : ℚ) = 1 + 1 by norm_num, add_div]
  linarith

end Kasumi.Impact.Bracket
#print axioms Kasumi.Impact.Bracket.point_holds
#print axioms Kasumi.Impact.Bracket.widen
#print axioms Kasumi.Impact.Bracket.width_nonneg
#print axioms Kasumi.Impact.Bracket.neg_holds
#print axioms Kasumi.Impact.Bracket.add_holds
#print axioms Kasumi.Impact.Bracket.sub_holds
#print axioms Kasumi.Impact.Bracket.mul_between
#print axioms Kasumi.Impact.Bracket.mul_holds
#print axioms Kasumi.Impact.Bracket.away_iff
#print axioms Kasumi.Impact.Bracket.inv_holds
#print axioms Kasumi.Impact.Bracket.div_holds
#print axioms Kasumi.Impact.Bracket.div_checked
#print axioms Kasumi.Impact.Bracket.div_rejects_zero
#print axioms Kasumi.Impact.Bracket.scale_pos
#print axioms Kasumi.Impact.Bracket.down_bounds
#print axioms Kasumi.Impact.Bracket.up_bounds
#print axioms Kasumi.Impact.Bracket.roundOut_holds
#print axioms Kasumi.Impact.Bracket.roundOut_width
