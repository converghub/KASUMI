import RealCenterSides

/-! Select the correct endpoint on each side of a rational separator, or eliminate an empty side. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S P : List Band} {I : Box ℚ}
variable {x y z l u r : ℝ} {s t a b : ℚ} {i j : Bool} {d : Ordering}


def leftDecision (L : System n) (S : List Band) (I : Box ℚ) (t a : ℚ)
    (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t) : Ordering :=
  let P := onLeft I a::S
  if h : anyPoint L P I then
    compareEdge L P S I true true t hi ((any_point ..).mp h) hs ht
  else .gt

def rightDecision (L : System n) (S : List Band) (I : Box ℚ) (t a : ℚ)
    (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t) : Ordering :=
  let P := onRight I a::S
  if h : anyPoint L P I then
    compareEdge L S P I false false t hi hs ((any_point ..).mp h) ht
  else .gt

theorem left_correct (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t)
    (hu : Extreme L S I true u) (a : ℚ) :
    Verdict (LeftPass L S I t u a (·≤·)) (LeftPass L S I t u a (·<·))
      (leftDecision L S I t a hi hs ht) := by
  rw [leftDecision]
  split
  · next h =>
      obtain ⟨x,hx⟩ := exists_edge ((any_point ..).mp h) true
      have hh := verdict_of_says (edge_answer hi ((any_point ..).mp h) hs ht hx hu)
      have hm : ∀ y, Legal L (onLeft I a::S) I y → y≤x := hx.optimal
      constructor
      · rw [hh.passes]
        exact ⟨fun hy => ⟨x,hx.legal,hy⟩,fun ⟨y,h₁,h₂⟩ => le_trans h₂ (hm y h₁)⟩
      rw [hh.improves]
      exact ⟨fun hy => ⟨x,hx.legal,hy⟩,fun ⟨y,h₁,h₂⟩ => lt_of_lt_of_le h₂ (hm y h₁)⟩
  next h =>
    constructor <;> refine iff_of_false (by simp) ?_ <;>
      rintro ⟨x,hx,_⟩ <;> exact h ((any_point ..).mpr ⟨x,hx⟩)

theorem right_correct (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t)
    (hl : Extreme L S I false l) (a : ℚ) :
    Verdict (RightPass L S I t l a (·≤·)) (RightPass L S I t l a (·<·))
      (rightDecision L S I t a hi hs ht) := by
  rw [rightDecision]
  split
  · next h =>
      obtain ⟨x,hx⟩ := exists_edge ((any_point ..).mp h) false
      have hh := verdict_of_says (edge_answer hi hs ((any_point ..).mp h) ht hl hx)
      have hm : ∀ y, Legal L (onRight I a::S) I y → x≤y := hx.optimal
      have hz := nonneg hi hx.legal.1
      constructor
      · rw [hh.passes]
        exact ⟨fun hy => ⟨x,hx.legal,hy⟩,fun ⟨y,h₁,h₂⟩ => le_trans (bend_mono ht hz (hm y h₁)) h₂⟩
      rw [hh.improves]
      exact ⟨fun hy => ⟨x,hx.legal,hy⟩,
        fun ⟨y,h₁,h₂⟩ => lt_of_le_of_lt (bend_mono ht hz (hm y h₁)) h₂⟩
  next h =>
    constructor <;> refine iff_of_false (by simp) ?_ <;>
      rintro ⟨x,hx,_⟩ <;> exact h ((any_point ..).mpr ⟨x,hx⟩)

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.left_correct
#print axioms Kasumi.Condition.RealCenter.right_correct
