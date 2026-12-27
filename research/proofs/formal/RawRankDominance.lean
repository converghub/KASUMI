import RawRankPositions

/-! Any compatible pairing obeys the ordered count restrictions. The pairing itself need not be sorted. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}

variable {B : List Span}

theorem monotone_count (f g : ℝ → ℝ) (h : U.Forall₂ (fun a b => 0<f a → 0<g b) V) :
    positive (U.map f) ≤ positive (V.map g) := by
  induction h with
  | nil => exact le_rfl
  | @cons x y U V h _ ih =>
    simp only [positive,List.map_cons,List.filter_cons,decide_eq_true_eq] at ih ⊢
    split_ifs with h₁ h₂ h₂
    · exact Nat.succ_le_succ ih
    · exact False.elim (h₂ (h h₁))
    · exact Nat.le.step ih
    · exact ih

theorem relation_low (h : Places U B) (w : ℚ) :
    U.Forall₂ (fun a b => 0<side a w false → 0<side b w false) (lows B) := by
  unfold Places at h
  induction h with
  | nil => exact .nil
  | @cons x y U B hx _ ih =>
    refine List.Forall₂.cons ?_ ih
    simp only [side,Bool.false_eq_true,if_false,sub_pos]
    exact fun h => lt_of_le_of_lt hx.1 h

theorem relation_high (h : Places U B) (w : ℚ) :
    U.Forall₂ (fun a b => 0<side a w true → 0<side b w true) (highs B) := by
  unfold Places at h
  induction h with
  | nil => exact .nil
  | @cons x y U B hx _ ih =>
    refine List.Forall₂.cons ?_ ih
    simp only [side,if_true,sub_pos]
    exact fun h => lt_of_lt_of_le h hx.2

theorem ordered_cuts (hs : Chain B) (h : Places U B) : ∀ c∈cuts B, Accept U c := by
  rw [all_cuts]
  intro i
  constructor
  · refine le_trans (monotone_count _ _ (relation_low h B[i].1)) ?_
    have hi : i.val<(lows B).length := by simp [lows]
    exact (lower_rank hs.1 hi B[i].1).mpr (by simp [lows])
  · refine le_trans (monotone_count _ _ (relation_high h B[i].2)) ?_
    have hi : i.val<(highs B).length := by simp [highs]
    have he := (upper_rank hs.2 hi B[i].2).mpr (by simp [highs])
    simp only [upper,Accept,show (highs B).length=B.length by simp [highs]] at he ⊢
    exact he

end Kasumi.RawRank
#print axioms Kasumi.RawRank.monotone_count
#print axioms Kasumi.RawRank.relation_low
#print axioms Kasumi.RawRank.relation_high
#print axioms Kasumi.RawRank.ordered_cuts
