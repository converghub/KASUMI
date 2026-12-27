import ConditionSide

/-! Replace endpoint comparison by a single closed feasibility test for two opposing one-sided bands. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

variable {f g b : Band} {d : Ordering}

variable {p : Pol}

def spanQ (I : Box ℚ) (b : Band) := Q (mag b.p) (bound I)
def wing (I : Box ℚ) (r opp : Bool) (b : Band) :=
  let t := if r then b.lo else b.hi
  if r == opp then { b with lo := -spanQ I b, hi := t }
  else { b with lo := t, hi := spanQ I b }

theorem checked_wing (hx : x∈interval I) (r opp : Bool) (b : Band) :
    Holds (wing I r opp b) x ↔ if opp then E (sideWall r b) x≤0 else 0≤E (sideWall r b) x := by
  have hh : |E b.p x| ≤ (spanQ I b:ℝ) := by
    rw [spanQ,Q_cast]
    exact majorize _ hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  cases r <;> cases opp <;>
    simp [Holds,sideWall,low,high,added,scaled,E,wing,h₁,h₂,←sub_eq_add_neg,sub_nonneg,sub_nonpos]

def Crossing (L : System n) (I : Box ℚ) (r : Bool) (f g : Band) :=
  ∃ x, x∈interval I ∧ Fits L x ∧ 0≤E (sideWall r f) x ∧ E (sideWall r g) x≤0

def cross (L : System n) (I : Box ℚ) (r : Bool) (f g : Band) :=
  let S := [wing I r false f,wing I r true g]
  (walk L S (route L S) I 0).yes

theorem wing_anti (hf : AntitoneOn (E f.p) {x | Fits L x}) (I : Box ℚ) (r opp : Bool) :
    AntitoneOn (E (wing I r opp f).p) {x | Fits L x} := by
  cases r <;> cases opp <;> exact hf

theorem cross_iff (hf : AntitoneOn (E f.p) {x | Fits L x})
    (hg : AntitoneOn (E g.p) {x | Fits L x}) :
    cross L I right f g=true ↔ Crossing L I right f g := by
  have hw : RightWay L [wing I right false f,wing I right true g] := by
    simp [RightWay,wing_anti hf,wing_anti hg]
  rw [cross,decidable_bands hw]
  apply exists_congr
  intro t
  simp only [Legal,Allow,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  apply and_congr_right
  intro ht
  simp [checked_wing ht]

end Kasumi.Condition
#print axioms Kasumi.Condition.checked_wing
#print axioms Kasumi.Condition.wing_anti
#print axioms Kasumi.Condition.cross_iff
