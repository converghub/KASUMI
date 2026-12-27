import RealCenterBranch

/-! An exact three-way test of realizability, including a singleton admissible window. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S P : List Band} {I : Box ℚ}
variable {x y z l u r : ℝ} {s t a b : ℚ} {i j : Bool} {d : Ordering}


def route (d : Ordering) (v : Unit → Bool) (f : d=.lt → Ordering) :=
  match d with
  | .gt => Ordering.gt
  | .eq => if v () then Ordering.eq else Ordering.gt
  | .lt => f rfl

theorem route_ok {p q : Prop} {v : Unit → Bool} {f : d=.lt → Ordering}
    (hg : d=.gt → ¬p ∧ ¬q) (he : d=.eq → (p ↔ v ()=true) ∧ ¬q)
    (hl : ∀ h : d=.lt, Verdict p q (f h)) :
    Verdict p q (route d v f) := by
  cases d
  · exact hl rfl
  · obtain ⟨hw,hn⟩ := he rfl
    simp only [route]
    split <;> rename_i h <;> exact ⟨by simp [hw,h],by simp [hn]⟩
  obtain ⟨hw,hn⟩ := hg rfl
  exact ⟨by simp [route,hw],by simp [route,hn]⟩

def evaluate (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ)
    (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t) : Ordering :=
  route (compareEdge L S S I false true (2*t) hi hs hs (by positivity))
    (fun _ => touches L S I t hi hs) (fun ha =>
      let a := divider L S I t hi hs ht ha
      combine (leftDecision L S I t a hi hs ht) (rightDecision L S I t a hi hs ht))

theorem correct (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t) (he : Envelope L S I l u) :
    Verdict (FitsCenter L S I t l u) (Inside L S I t l u) (evaluate L S I t hi hs ht) := by
  have hh := edge_answer hi hs hs (show 0≤2*t by positivity) he.lower he.upper
  unfold evaluate
  refine route_ok ?_ ?_ ?_
  · intro ha
    rw [ha] at hh
    have hm : l<bend (↑(2*t):ℝ) u := hh
    exact ⟨fun h => (not_le.mpr hm) (escapes hi ht he h),fun h => (not_le.mpr hm) (escapes_strict hi ht he h).le⟩
  · intro ha
    rw [ha] at hh
    have hm : bend (↑(2*t):ℝ) u=l := hh
    exact ⟨(at_limit hi ht he hm).trans (touch_exact hi hs ht he hm).symm,
      fun h => (not_lt.mpr hm.ge) (escapes_strict hi ht he h)⟩
  intro ha
  obtain ⟨hc,hd⟩ := test_sides (S:=S) (L:=L) hi ht (divide_at hi hs ht ha he)
  rw [hc,hd]
  exact merge (left_correct hi hs ht he.upper _) (right_correct hi hs ht he.lower _)

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.route_ok
#print axioms Kasumi.Condition.RealCenter.correct
