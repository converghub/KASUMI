import ConditionTree
import ConditionShift

/-! Fast local acceptance and rejection remain sound for nonmonotone bands. Failure of both tests invokes the full common-root and PSD checks. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

def qualifies (L : System n) (S : List Band) (w : ℚ) :=
  decide (route L [] w=.eq ∧ ∀ b∈S, b.lo≤Q b.p w ∧ Q b.p w≤b.hi)

def negativeAt (I : Box ℚ) (p : Pol) :=
  bright (scale (-1) (recenter I.1 p.reverse)) (0,width I)

def prune (L : System n) (S : List Band) (I : Box ℚ) :=
  if qualifies L S (mid I) then some true
  else if (walls S).any (negativeAt I) then some false
  else inspect L S I

theorem empty_direction (L : System n) : RightWay L [] := by simp [RightWay]

theorem qualifies_iff (L : System n) (S : List Band) (w : ℚ) :
    qualifies L S w=true ↔ Allow L S w := by
  have hb (b : Band) : Holds b w ↔ b.lo≤Q b.p w ∧ Q b.p w≤b.hi := by
    rw [Holds,←Q_cast,Set.mem_Icc,Rat.cast_le,Rat.cast_le]
  simp [qualifies,equal_iff (empty_direction L),Allow,hb]

theorem midpoint_in (hi : I.1≤I.2) : (↑(mid I):ℝ)∈interval I := by
  simp only [interval,Set.mem_Icc,Rat.cast_le,mid]
  constructor <;> linarith

theorem negative_at {p : Pol} (hh : negativeAt I p=true) (hx : x∈interval I) : E p x<0 := by
  have hv : x-I.1∈interval (0,width I) := by
    simp only [interval,Set.mem_Icc,width,Rat.cast_zero,Rat.cast_sub]
    exact ⟨sub_nonneg.mpr hx.1,sub_le_sub_right hx.2 _⟩
  simpa [scaled,recentered] using bright_pos hh hv

theorem prune_sound {r : Bool} (hi : I.1≤I.2) (hp : prune L S I=some r) :
    r=true ↔ Possible L S I := by
  rw [prune] at hp
  split at hp
  · obtain rfl := Option.some.inj hp
    exact iff_of_true rfl ⟨↑(mid I),midpoint_in hi,(qualifies_iff ..).mp ‹_›⟩
  split at hp
  · rename_i hn
    obtain rfl := Option.some.inj hp
    obtain ⟨p,hm,hb⟩ := List.any_eq_true.mp hn
    refine iff_of_false (by decide) ?_
    rintro ⟨x,hx,_,hs⟩
    exact not_le.mpr (negative_at hb hx) ((wall_iff ..).mpr hs p hm)
  exact inspected hi hp

theorem prune_none (hp : prune L S I=none) : inspect L S I=none := by
  rw [prune] at hp
  split_ifs at hp
  exact hp

end Kasumi.Condition
#print axioms Kasumi.Condition.empty_direction
#print axioms Kasumi.Condition.qualifies_iff
#print axioms Kasumi.Condition.midpoint_in
#print axioms Kasumi.Condition.negative_at
#print axioms Kasumi.Condition.prune_sound
#print axioms Kasumi.Condition.prune_none
