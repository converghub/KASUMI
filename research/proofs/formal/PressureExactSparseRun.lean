import PressureExactCadence

/-! Tail recursion for scheduled pressure queries. Termination witnesses have no runtime fields. The report counts exactly one reading per midpoint and one per extra probe. -/
namespace Kasumi.PressureExact
open PressureWork

def Promised (o : Reader) (q : ℚ) (w : Window) (n : ℕ) :=
  ∃ F M x, Calibrated F o M ∧ x ∈ Domain ∧ PeakAt F x ∧ Contains x w ∧
    w.depth ≤ n ∧ Enough x (F x) M q n

def WillStop (o : Reader) (q : ℚ) (w : Window) := ∃ n, Promised o q w n

variable {o : Reader} {q : ℚ} {w z : Window}

open Classical in
noncomputable def boundAt (h : WillStop o q w) := Nat.find h

theorem advance_promise (h : WillStop o q w) (he : (inspectStage o q w).result=.inr z) :
    Promised o q z (boundAt h) ∧ z.depth=w.depth+1 := by
  classical
  have hn : Promised o q w (boundAt h) := Nat.find_spec h
  obtain ⟨F,M,x,hc,hx,hp,hw,hd,hs⟩ := hn
  obtain ⟨hz,hd'⟩ := gate_step hc hx hp hw he
  refine ⟨⟨F,M,x,hc,hx,hp,hz,?_,hs⟩,hd'⟩
  have hlt : w.depth ≠ boundAt h := by
    intro ht
    rw [←ht] at hs
    exact gate_exclusion hc hx hp hw he hs
  omega

theorem still_promised (h : WillStop o q w) (he : (inspectStage o q w).result=.inr z) :
    WillStop o q z :=
  ⟨_,(advance_promise h he).1⟩

theorem remaining_queries (h : WillStop o q w) (he : (inspectStage o q w).result=.inr z) :
    boundAt (still_promised h he)-z.depth < boundAt h-w.depth := by
  classical
  obtain ⟨hp,he'⟩ := advance_promise h he
  have ht : boundAt (still_promised h he) ≤ boundAt h := Nat.find_min' _ hp
  obtain ⟨_,_,_,_,_,_,_,hd,_⟩ := hp
  omega

structure Measured where
  report : Report
  calls : ℕ
  deriving Repr

def marchQueries (o : Reader) (q : ℚ) (w : Window) (used : ℕ) (h : WillStop o q w) :
    Measured :=
  let next := inspectStage o q w
  match he : next.result with
  | .inl r => ⟨r,used+next.calls⟩
  | .inr z => marchQueries o q z (used+next.calls) (still_promised h he)
termination_by boundAt h-w.depth
decreasing_by exact remaining_queries h he

theorem measured_valid {F : ℝ → ℝ} {M x : ℝ} (hc : Calibrated F o M)
    (hx : x ∈ Domain) (hp : PeakAt F x) (hw : Contains x w)
    (n used : ℕ) (hn : Enough x (F x) M q (w.depth+n)) (h : WillStop o q w) :
    let r := marchQueries o q w used h
    Certificate F q r.report ∧ Located o x r.report ∧ r.report.window.depth ≤ w.depth+n ∧
    r.calls+budget w.depth ≤ used+budget (r.report.window.depth+1) := by
  induction n generalizing w used with
  | zero =>
    rw [marchQueries]
    dsimp only
    split
    · rename_i r he
      obtain ⟨ha,hb,hh⟩ := gate_certificate hc hx hp hw he
      have hs := inspect_bill o q w
      exact ⟨ha,hb,by rw [hh];exact le_rfl,by rw [hh];dsimp only;omega⟩
    rename_i z he
    exact (gate_exclusion hc hx hp hw he hn).elim
  | succ n ih =>
    rw [marchQueries]
    dsimp only
    split
    · rename_i r he
      obtain ⟨ha,hb,hh⟩ := gate_certificate hc hx hp hw he
      have hs := inspect_bill o q w
      exact ⟨ha,hb,by rw [hh];omega,by rw [hh];dsimp only;omega⟩
    rename_i z he
    obtain ⟨hz,hd⟩ := gate_step hc hx hp hw he
    have hn' : Enough x (F x) M q (z.depth+n) := by
      rw [hd,show w.depth+1+n=w.depth+(n+1) by omega]
      exact hn
    obtain ⟨ha,hb,hu,hs⟩ := ih hz (used+(inspectStage o q w).calls) hn' (still_promised h he)
    have hbill := inspect_bill o q w
    rw [hd] at hs
    exact ⟨ha,hb,by omega,by omega⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.advance_promise
#print axioms Kasumi.PressureExact.still_promised
#print axioms Kasumi.PressureExact.remaining_queries
#print axioms Kasumi.PressureExact.measured_valid
