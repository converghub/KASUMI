import ConditionSplitRisk
import ConditionCross

/-! Compare any two attained endpoints after the positive fractional linear transformation. The two constraint lists may be different. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S P : List Band} {I : Box ℚ}
variable {x y z l u r : ℝ} {s t a b : ℚ} {i j : Bool} {d : Ordering}


theorem nonneg (hi : 0≤I.1) (hx : x∈interval I) : 0≤x :=
  (show (0:ℝ)≤I.1 by exact_mod_cast hi).trans hx.1

theorem lift_bend (ht : 0≤t) (hx : 0≤x) : 0≤bend (t:ℝ) x :=
  div_nonneg hx (by positivity)

theorem shrink (ht : 0≤t) (hx : 0≤x) : bend (t:ℝ) x≤x :=
  div_le_self hx (by simp only [le_add_iff_nonneg_right]; positivity)

theorem doubled (ht : 0≤t) (hx : 0≤x) :
    bend (↑(2*t):ℝ) x=bend (t:ℝ) (bend (t:ℝ) x) := by
  push_cast
  unfold bend
  have hh : 0≤x/(1+(t:ℝ)*x) := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  left
  ring

theorem increasing (ht : 0≤t) (hx : 0≤x) (hy : x<y) :
    bend (t:ℝ) x<bend (t:ℝ) y := by
  have hy' := hx.trans hy.le
  unfold bend
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem reflects (ht : 0≤t) (hy : 0≤y)
    (h : bend (t:ℝ) x≤bend (t:ℝ) y) : x≤y :=
  le_of_not_gt (fun hc => (not_le.mpr (increasing ht hy hc)) h)

theorem exists_edge (h : Possible L S I) (i : Bool) : ∃ x, Extreme L S I i x := by
  obtain ⟨l,u,e⟩ := envelope h
  cases i
  · exact ⟨l,e.lower⟩
  exact ⟨u,e.upper⟩

theorem ready (hi : 0≤I.1) (hs : Possible L S I) (hp : Possible L P I)
    (i j : Bool) (ht : 0≤t) :
    ReadyToCompare t (barriers L S I) (barriers L P I) (reach L S I i) (reach L P I j) := by
  obtain ⟨x,hx⟩ := exists_edge hs i
  obtain ⟨y,hy⟩ := exists_edge hp j
  exact ⟨ht,x,y,restart_track hx hx hi,restart_track hy hy hi⟩

def compareEdge (L : System n) (S P : List Band) (I : Box ℚ)
    (i j : Bool) (t : ℚ) (hi : 0≤I.1) (hs : Possible L S I) (hp : Possible L P I) (ht : 0≤t) :=
  (compareBoxes t (barriers L S I) (barriers L P I) (reach L S I i)
    (reach L P I j) 0 (ready hi hs hp i j ht)).outcome

theorem edge_answer (hi : 0≤I.1) (hs : Possible L S I) (hp : Possible L P I)
    (ht : 0≤t) (hx : Extreme L S I i x) (hy : Extreme L P I j y) :
    Says (bend (t:ℝ) y) x (compareEdge L S P I i j t hi hs hp ht) :=
  compareBoxes_sound (restart_track hx hx hi) (restart_track hy hy hi) 0 (ready hi hs hp i j ht)

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.nonneg
#print axioms Kasumi.Condition.RealCenter.lift_bend
#print axioms Kasumi.Condition.RealCenter.shrink
#print axioms Kasumi.Condition.RealCenter.doubled
#print axioms Kasumi.Condition.RealCenter.increasing
#print axioms Kasumi.Condition.RealCenter.reflects
#print axioms Kasumi.Condition.RealCenter.exists_edge
#print axioms Kasumi.Condition.RealCenter.ready
#print axioms Kasumi.Condition.RealCenter.edge_answer
