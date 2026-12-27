import MomentNext

/-! A signed divided difference, including the diagonal. Keeping this case handles coincident roots at either end. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def back : List ℝ → ℝ[X]
  | [] => 1
  | h::L => (C h-X)*back L

def chord (P : ℝ[X]) (x y : ℝ) : ℝ :=
  if x=y then -P.derivative.eval x else (P.eval x-P.eval y)/(y-x)

theorem chord_level (h : P-Q=C a) (x y : ℝ) : chord P x y=chord Q x y := by
  rw [sub_eq_iff_eq_add.mp h]
  simp only [chord,map_add,derivative_C,zero_add,eval_add,eval_C]
  split <;> ring

theorem back_eval (x a : ℝ) (U : List ℝ) :
    (back (a::U)).eval x=(a-x)*(back U).eval x := by
  rw [back,eval_mul,eval_sub,eval_C,eval_X]

theorem chord_next (a x y : ℝ) (U : List ℝ) :
    chord (back (a::U)) x y=(a-x)*chord (back U) x y+(back U).eval y := by
  rw [chord,chord]
  split_ifs with h
  · subst y
    rw [back,derivative_mul,map_sub,derivative_C,derivative_X]
    simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_zero,eval_one]
    ring
  rw [back_eval,back_eval]
  field_simp [sub_ne_zero.mpr (Ne.symm h)]
  ring

theorem chord_empty (x y : ℝ) : chord (back []) x y=0 := by simp [back,chord]

theorem chord_roots (a b : ℝ) (U : List ℝ) : chord (back (a::b::U)) a b=0 := by
  rw [chord_next,back_eval]
  ring

theorem left_positive (h : ∀ u∈U, x<u) : 0<(back U).eval x := by
  induction U with
  | nil => simp [back]
  | cons u U ih =>
    rw [back_eval]
    exact mul_pos (sub_pos.mpr (h _ List.mem_cons_self)) (ih fun z hz => h z (by simp [hz]))

theorem left_closed (h : ∀ u∈U, x≤u) : 0≤(back U).eval x := by
  induction U with
  | nil => simp [back]
  | cons u U ih =>
    rw [back_eval]
    exact mul_nonneg (sub_nonneg.mpr (h _ List.mem_cons_self)) (ih fun z hz => h z (by simp [hz]))

theorem chord_positive (hu : U≠[]) (h : ∀ u∈U, x<u) (h' : ∀ u∈U, y≤u) :
    0<chord (back U) x y := by
  induction U with
  | nil => exact False.elim (hu rfl)
  | cons u U ih =>
    rw [chord_next]
    rcases eq_or_ne U [] with rfl|hne
    · rw [chord_empty]
      simp [back]
    have hp := ih hne (fun z hz => h z (by simp [hz])) (fun z hz => h' z (by simp [hz]))
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h _ List.mem_cons_self)) hp)
      (left_closed (fun z hz => h' z (by simp [hz])))

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.chord_level
#print axioms Kasumi.InteriorRank.back_eval
#print axioms Kasumi.InteriorRank.chord_next
#print axioms Kasumi.InteriorRank.chord_empty
#print axioms Kasumi.InteriorRank.chord_roots
#print axioms Kasumi.InteriorRank.left_positive
#print axioms Kasumi.InteriorRank.left_closed
#print axioms Kasumi.InteriorRank.chord_positive
