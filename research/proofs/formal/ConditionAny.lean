import ConditionFork
import ConditionPrune

/-! A complete, executable feasibility decision for arbitrary polynomial bands, including disconnected or finite feasible sets. The recursive search is well-founded under the unresolved-cell relation. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

def anyPoint (L : System n) (S : List Band) (I : Box ℚ) : Bool :=
  if _hi : I.1≤I.2 then
    match _hp : prune L S I with
    | some b => b
    | none =>
      let w := route L [] (mid I)
      (decide (w≠.lt) && anyPoint L S (part I false)) ||
        (decide (w≠.gt) && anyPoint L S (part I true))
  else false
termination_by (⟨I⟩ : Work L S)
decreasing_by
  all_goals first | exact descends _hi (prune_none _hp) false | exact descends _hi (prune_none _hp) true

theorem any_point (L : System n) (S : List Band) (I : Box ℚ) :
    anyPoint L S I=true ↔ Possible L S I := by
  induction I using (child_wf L S).induction with
  | h I ih =>
    rw [anyPoint]
    split
    · rename_i hi
      split
      · exact prune_sound hi ‹_›
      rename_i hp
      have hh := prune_none hp
      have hl := ih (part I false) ⟨hi,hh,_,rfl⟩
      have hr := ih (part I true) ⟨hi,hh,_,rfl⟩
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,hl,hr]
      rw [parts_cover hi]
      exact or_congr (and_iff_right_of_imp skip_lower) (and_iff_right_of_imp skip_upper)
    rename_i hi
    exact iff_of_false (by simp) fun ⟨_,hx,_⟩ => hi (box_order hx)

end Kasumi.Condition
#print axioms Kasumi.Condition.any_point
