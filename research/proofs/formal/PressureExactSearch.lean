import PressureExactRecover

/-! One stage evaluates the midpoint and, only while unresolved, the continued-fraction candidate. A complete report proves a strict inequality or an exactly attained value. -/
namespace Kasumi.PressureExact
structure Reading where
  value : ℚ
  slope : ℚ
  deriving Repr, DecidableEq

structure Window where
  low : ℚ
  high : ℚ
  depth : ℕ
  deriving Repr, DecidableEq

def initial : Window := ⟨0,1,0⟩
def center (w : Window) := (w.low+w.high)/2
def proposed (w : Window) := recover w.depth w.low w.high
def branch (w : Window) (d : ℚ) :=
  if 0 < d then Window.mk (center w) w.high (w.depth+1)
  else Window.mk w.low (center w) (w.depth+1)

structure Report where
  window : Window
  atParam : ℚ
  sample : Reading
  deriving Repr, DecidableEq

def lower (r : Report) := r.sample.value
def gain (w : Window) (t d : ℚ) := max ((w.low-t)*d) ((w.high-t)*d)
def upper (r : Report) := lower r+gain r.window r.atParam r.sample.slope

def complete (q : ℚ) (r : Report) : Bool :=
  decide (q < lower r ∨ upper r < q ∨ upper r = lower r)

def sign (q : ℚ) (r : Report) : Ordering :=
  if q < lower r then .gt else if upper r < q then .lt else .eq

abbrev Reader := ℚ → Reading

def point (o : Reader) (w : Window) (t : ℚ) := Report.mk w t (o t)

def stage (o : Reader) (q : ℚ) (w : Window) : Report ⊕ Window :=
  let m := point o w (center w)
  if complete q m then .inl m
  else let c := point o w (proposed w)
       if complete q c then .inl c else .inr (branch w m.sample.slope)

theorem finished (q : ℚ) (r : Report) :
    complete q r=true ↔ q < lower r ∨ upper r < q ∨ upper r = lower r :=
  decide_eq_true_iff

theorem pending (q : ℚ) (r : Report) :
    ¬ complete q r=true ↔ lower r ≤ q ∧ q ≤ upper r ∧ upper r ≠ lower r := by
  rw [finished]
  simp only [not_or,not_lt,ne_eq]

theorem accept_stage (o : Reader) (q : ℚ) (w : Window) (r : Report)
    (h : stage o q w = .inl r) :
    (r=point o w (center w) ∨ r=point o w (proposed w)) ∧ complete q r=true := by
  unfold stage at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨Or.inl rfl,by assumption⟩
  split at h
  · cases h
    exact ⟨Or.inr rfl,by assumption⟩
  cases h

theorem continue_stage (o : Reader) (q : ℚ) (w z : Window)
    (h : stage o q w = .inr z) :
    ¬complete q (point o w (center w))=true ∧
    ¬complete q (point o w (proposed w))=true ∧ z=branch w (o (center w)).slope := by
  unfold stage at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact ⟨by assumption,by assumption,rfl⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.finished
#print axioms Kasumi.PressureExact.pending
#print axioms Kasumi.PressureExact.accept_stage
#print axioms Kasumi.PressureExact.continue_stage
