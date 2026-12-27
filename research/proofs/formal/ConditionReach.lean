import ConditionAny
import ConditionEnvelope

/-! Two biased searches based on exact subinterval feasibility locate both endpoints of the convex hull of an arbitrary posterior set. A gap is never used as a witness. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

def takeSide (L : System n) (S : List Band) (right : Bool) (I : Box ℚ) :=
  if anyPoint L S (part I right) then right else !right

def reach (L : System n) (S : List Band) (I : Box ℚ) (right : Bool) : ℕ → Box ℚ
  | 0 => I
  | k+1 =>
    let J := reach L S I right k
    part J (takeSide L S right J)

theorem inside_part (hi : I.1≤I.2) (b : Bool) : interval (part I b)⊆interval I := by
  intro x hx
  have h₁ : (I.1:ℝ)≤(part I b).1 := by exact_mod_cast (divides hi b).1
  have h₂ : ((part I b).2:ℝ)≤I.2 := by exact_mod_cast (divides hi b).2.2.1
  exact ⟨h₁.trans hx.1,hx.2.trans h₂⟩

theorem preferred (h : Extreme L S I right x) (hf : Possible L S (part I right)) :
    x∈interval (part I right) := by
  obtain ⟨y,hy,hh⟩ := hf
  have hu := h.optimal y ⟨inside_part (box_order h.legal.1) right hy,hh⟩
  cases right with
  | false => exact ⟨h.legal.1.1,(show x≤y from hu).trans hy.2⟩
  | true => exact ⟨hy.1.trans (show y≤x from hu),h.legal.1.2⟩

theorem other_side (h : Extreme L S I right x) (hn : ¬Possible L S (part I right)) :
    x∈interval (part I (!right)) := by
  have hh : x∉interval (part I right) := fun hx => hn ⟨x,hx,h.legal.2⟩
  cases right with
  | false =>
    refine ⟨le_of_not_gt fun hv => hh ?_,h.legal.1.2⟩
    exact ⟨h.legal.1.1,hv.le⟩
  | true =>
    refine ⟨h.legal.1.1,le_of_not_gt fun hv => hh ?_⟩
    exact ⟨hv.le,h.legal.1.2⟩

theorem takes (h : Extreme L S I right x) :
    Extreme L S (part I (takeSide L S right I)) right x := by
  refine restrict_extreme h ?_ (inside_part (box_order h.legal.1) _)
  rw [takeSide]
  split
  · exact preferred h ((any_point ..).mp ‹_›)
  exact other_side h fun hh => (show anyPoint L S (part I right)≠true from ‹_›)
    ((any_point ..).mpr hh)

theorem reaches (h : Extreme L S I right x) (k : ℕ) :
    Extreme L S (reach L S I right k) right x := by
  induction k with
  | zero => exact h
  | succ k ih => exact takes ih

theorem reach_box (h : Extreme L S I right x) (k : ℕ) :
    Bracket (br I) x k (br (reach L S I right k)) := by
  have hh := (reaches h k).legal.1
  induction k with
  | zero => exact ⟨le_rfl,hh.1,hh.2,le_rfl,by simp [reach]⟩
  | succ k ih =>
    have hv := (reaches h k).legal.1
    specialize ih hv
    let J := reach L S I right k
    let d := takeSide L S right J
    have ht := divides (box_order hv) d
    have h₁ : (br J).1≤(br (part J d)).1 := by simpa [br] using ht.1
    have h₂ : (br (part J d)).2≤(br J).2 := by simpa [br] using ht.2.2.1
    refine ⟨ih.left.trans h₁,hh.1,hh.2,h₂.trans ih.right,?_⟩
    change (↑(part J d).2:ℝ)-(↑(part J d).1:ℝ)=_
    rw [←Rat.cast_sub]
    change (↑(width (part J d)):ℝ)=_
    rw [ht.2.2.2,Rat.cast_div,Rat.cast_ofNat,width,Rat.cast_sub]
    have hw : ((J.2:ℝ)-J.1)=((br I).2-(br I).1)/2^k := ih.width
    rw [hw,pow_succ]
    ring

end Kasumi.Condition
#print axioms Kasumi.Condition.inside_part
#print axioms Kasumi.Condition.preferred
#print axioms Kasumi.Condition.other_side
#print axioms Kasumi.Condition.takes
#print axioms Kasumi.Condition.reaches
#print axioms Kasumi.Condition.reach_box
