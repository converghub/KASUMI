import CutForm

/-! Elimination with certificate extraction over any ordered field, including a zero diagonal with a nonzero row. Dimension drops by one in every recursive branch. -/
namespace Kasumi.Cut
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

def flare (M : Mat F (n+1)) : Vec F (n+1) :=
  join (-(q (tail M) (row M)+1)/(2*pair (row M) (row M))) (row M)

def lift (M : Mat F (n+1)) (v : Vec F n) : Vec F (n+1) :=
  join (-(pair (row M) v/entry M)) v

def witness : (n : ℕ) → Mat F n → Option (Vec F n)
  | 0, _ => none
  | n+1, M =>
    if entry M < 0 then some (join 1 0)
    else if entry M = 0 then
      if pair (row M) (row M) = 0 then (witness n (tail M)).map (join 0)
      else some (flare M)
    else (witness n (schur M)).map (lift M)

def Correct (M : Mat F n) (w : Option (Vec F n)) : Prop :=
  match w with
  | none => ∀ v, 0 ≤ q M v
  | some v => q M v < 0

variable (M : Mat F (n+1))

theorem negative_entry (ha : entry M < 0) : q M (join 1 0) < 0 := by
  rw [expand]
  simpa [pair,q] using ha

theorem off_diagonal (ha : entry M = 0) (hb : pair (row M) (row M) ≠ 0) :
    q M (flare M) = -1 := by
  rw [flare,expand,ha]
  field_simp
  ring

theorem zero_pivot (ha : entry M = 0) (hb : pair (row M) (row M) = 0)
    {w : Option (Vec F n)} (hw : Correct (tail M) w) :
    Correct M (w.map (join 0)) := by
  cases w with
  | none =>
    intro v
    rw [←join_all v,zero_row M _ _ ha hb]
    exact hw _
  | some v =>
    change q M (join 0 v) < 0
    rw [zero_row M _ _ ha hb]
    exact hw

theorem positive_pivot (ha : 0 < entry M) {w : Option (Vec F n)}
    (hw : Correct (schur M) w) : Correct M (w.map (lift M)) := by
  cases w with
  | none =>
    intro v
    rw [←join_all v,complete M _ _ ha.ne']
    exact add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (hw _)
  | some v =>
    change q M (lift M v) < 0
    rw [lift,complete M _ _ ha.ne',neg_add_cancel,zero_pow (by decide : 2≠0),mul_zero,zero_add]
    exact hw

theorem correct (M : Mat F n) : Correct M (witness n M) := by
  induction n with
  | zero =>
    intro v
    simp [q]
  | succ n ih =>
    rw [witness]
    split_ifs with ha hb hc
    · exact negative_entry M ha
    · exact zero_pivot M hb hc (ih _)
    · change q M (flare M) < 0
      rw [off_diagonal M hb hc]
      exact neg_one_lt_zero
    exact positive_pivot M (lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm hb)) (ih _)

end Kasumi.Cut
#print axioms Kasumi.Cut.negative_entry
#print axioms Kasumi.Cut.off_diagonal
#print axioms Kasumi.Cut.zero_pivot
#print axioms Kasumi.Cut.positive_pivot
#print axioms Kasumi.Cut.correct
