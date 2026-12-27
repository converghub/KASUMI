import CutCast
import CutEnclose

noncomputable section
namespace Kasumi.Cut
open Finset
variable {n : ℕ}

def lr (A : Line ℚ n) : Line ℝ n := (mr A.1, mr A.2)
def br (I : Box ℚ) : Box ℝ := (I.1,I.2)

theorem witness_real (M : Mat ℚ n) : witness n (mr M) = (witness n M).map vr := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [witness,witness,pivot_real,row_real,pair_real]
    simp only [Rat.cast_lt_zero,Rat.cast_eq_zero,tail_real,schur_real,ih]
    split_ifs
    · exact congrArg some (one_real n)
    · cases witness n (tail M) with
      | none => rfl
      | some w =>
        exact congrArg some (by simpa using join_real w 0)
    · exact congrArg some (flare_real M)
    cases witness n (schur M) with
    | none => rfl
    | some w => exact congrArg some (lift_real M w)

theorem at_real (A : Line ℚ n) (c : ℚ) :
    atValue (lr A) (↑c) = mr (atValue A c) := by
  ext i j
  simp [atValue,lr,mr]

theorem compare_real (A : Line ℚ n) (c : ℚ) :
    compareOne (lr A) (↑c) = compareOne A c := by
  rw [compareOne,at_real,witness_real,compareOne]
  cases witness n (atValue A c) <;> simp [lr,q_real]

theorem group_real (L : List (Line ℚ n)) (c : ℚ) :
    group (L.map lr) (↑c) = group L c := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    rw [List.map_cons,group,compare_real,group,ih]

theorem mid_real (I : Box ℚ) : mid (br I) = ↑(mid I) := by simp [mid,br]

theorem bisect_real (L : List (Line ℚ n)) (upper : Bool) (k : ℕ) (I : Box ℚ) :
    bisect (group (L.map lr)) upper k (br I) = br (bisect (group L) upper k I) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bisect,ih,bisect]
    rw [mid_real,group_real]
    split <;> rfl

end Kasumi.Cut
#print axioms Kasumi.Cut.witness_real
#print axioms Kasumi.Cut.at_real
#print axioms Kasumi.Cut.compare_real
#print axioms Kasumi.Cut.group_real
#print axioms Kasumi.Cut.mid_real
#print axioms Kasumi.Cut.bisect_real
