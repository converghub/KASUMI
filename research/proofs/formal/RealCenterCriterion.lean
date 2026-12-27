import RealCenterTouch
import RealCenterDivide

/-! Feasible and strictly feasible centers correspond to two rationally related cuts. At the information radius the interval collapses to a single product. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S P : List Band} {I : Box ℚ}
variable {x y z l u r : ℝ} {s t a b : ℚ} {i j : Bool} {d : Ordering}


def FitsCenter (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ)
    (l u : ℝ) :=
  ∃ x, Legal L S I x ∧ bend (t:ℝ) u≤x ∧ bend (t:ℝ) x≤l

def Inside (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ)
    (l u : ℝ) :=
  ∃ x, Legal L S I x ∧ bend (t:ℝ) u<x ∧ bend (t:ℝ) x<l

structure Verdict (ok strict : Prop) (d : Ordering) : Prop where
  passes : d≠.gt ↔ ok
  improves : d=.lt ↔ strict

def combine : Ordering → Ordering → Ordering
  | .lt,_ | _,.lt => .lt
  | .eq,_ | _,.eq => .eq
  | .gt,.gt => .gt

theorem merge {p q f g : Prop} {v : Ordering}
    (h : Verdict p q d) (k : Verdict f g v) :
    Verdict (p∨f) (q∨g) (combine d v) := by
  constructor
  · rw [←h.passes,←k.passes]
    cases d <;> cases v <;> simp [combine]
  rw [←h.improves,←k.improves]
  cases d <;> cases v <;> simp [combine]

theorem verdict_of_says (h : Says x y d) : Verdict (x≤y) (x<y) d := by
  cases d <;> simp only [Says] at h
  · constructor <;> simp [h,h.le]
  · subst y; constructor <;> simp
  constructor <;> simp [not_le.mpr h,not_lt.mpr h.le]

theorem flags (h : Verdict (FitsCenter L S I t l u) (Inside L S I t l u) d) :
    d=.eq ↔ FitsCenter L S I t l u ∧ ¬Inside L S I t l u := by
  rw [←h.passes,←h.improves]
  cases d <;> decide

theorem escapes (hi : 0≤I.1) (ht : 0≤t) (he : Envelope L S I l u)
    (h : FitsCenter L S I t l u) :
    bend (↑(2*t):ℝ) u≤l := by
  obtain ⟨x,_,h1,h2⟩ := h
  have hu := nonneg hi he.upper.legal.1
  rw [doubled ht hu]
  exact (bend_mono ht (lift_bend ht hu) h1).trans h2

theorem escapes_strict (hi : 0≤I.1) (ht : 0≤t) (he : Envelope L S I l u)
    (h : Inside L S I t l u) :
    bend (↑(2*t):ℝ) u<l := by
  obtain ⟨x,_,h1,h2⟩ := h
  have hu := nonneg hi he.upper.legal.1
  rw [doubled ht hu]
  exact (increasing ht (lift_bend ht hu) h1).trans h2

theorem at_limit (hi : 0≤I.1) (ht : 0≤t) (he : Envelope L S I l u)
    (hh : bend (↑(2*t):ℝ) u=l) :
    FitsCenter L S I t l u ↔ Legal L S I (bend (t:ℝ) u) := by
  have hu := nonneg hi he.upper.legal.1
  rw [doubled ht hu] at hh
  constructor
  · rintro ⟨x,hx,h1,h2⟩
    have heq := h1.antisymm (reflects ht (lift_bend ht hu) (h2.trans_eq hh.symm))
    rw [heq];exact hx
  exact fun hx => ⟨_,hx,le_rfl,hh.le⟩

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.merge
#print axioms Kasumi.Condition.RealCenter.verdict_of_says
#print axioms Kasumi.Condition.RealCenter.flags
#print axioms Kasumi.Condition.RealCenter.escapes
#print axioms Kasumi.Condition.RealCenter.escapes_strict
#print axioms Kasumi.Condition.RealCenter.at_limit
