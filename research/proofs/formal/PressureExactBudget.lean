import PressureExactSearch

/-! A single midpoint query per stage, with a second reconstruction query only at depths k²−1. The square-root overhead is counted by an explicit budget. -/
namespace Kasumi.PressureExact
def gate (n : ℕ) : Prop := n.sqrt < (n+1).sqrt
instance gateDecidable (n : ℕ) : Decidable (gate n) := Nat.decLt _ _

def budget (n : ℕ) := n+n.sqrt
def visit (n : ℕ) := (n.sqrt+1)^2-1

theorem increasing {n m : ℕ} (h : n ≤ m) : budget n ≤ budget m :=
  Nat.add_le_add h (Nat.sqrt_le_sqrt h)

theorem bill_one (n : ℕ) : budget n + 1 ≤ budget (n+1) := by
  unfold budget
  have h := Nat.sqrt_le_sqrt (show n≤n+1 by omega)
  omega

theorem bill_two (n : ℕ) (h : gate n) : budget n + 2 ≤ budget (n+1) := by
  unfold budget
  unfold gate at h
  omega

theorem next_visit (n : ℕ) : n ≤ visit n := by
  have hh : n < (n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
  unfold visit
  omega

theorem visit_eq (n : ℕ) : visit n+1=(n.sqrt+1)^2 := by
  unfold visit
  have hh : n < (n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
  omega

theorem visit_root (n : ℕ) : (visit n+1).sqrt=n.sqrt+1 := by
  rw [visit_eq,eq_comm,Nat.eq_sqrt']
  exact ⟨le_rfl,by nlinarith [Nat.zero_le n.sqrt]⟩

theorem gate_visit (n : ℕ) : gate (visit n) := by
  rw [gate,visit_root,Nat.sqrt_lt',←visit_eq]
  exact Nat.lt_succ_self _

theorem bill_contact (n : ℕ) : budget (visit n+1) ≤ n+3*n.sqrt+2 := by
  unfold budget
  rw [visit_root,visit_eq]
  nlinarith only [Nat.sqrt_le' n]

structure ReadingStep where
  result : Report ⊕ Window
  calls : ℕ

def inspectStage (o : Reader) (q : ℚ) (w : Window) : ReadingStep :=
  let m := point o w (center w)
  if complete q m then ⟨.inl m,1⟩
  else if gate w.depth then
    let r := point o w (proposed w)
    if complete q r then ⟨.inl r,2⟩ else ⟨.inr (branch w m.sample.slope),2⟩
  else ⟨.inr (branch w m.sample.slope),1⟩

theorem inspect_bill (o : Reader) (q : ℚ) (w : Window) :
    budget w.depth+(inspectStage o q w).calls ≤ budget (w.depth+1) := by
  unfold inspectStage
  dsimp only
  split
  · exact bill_one _
  split
  · rename_i hh
    split <;> exact bill_two _ hh
  exact bill_one _

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.increasing
#print axioms Kasumi.PressureExact.bill_one
#print axioms Kasumi.PressureExact.bill_two
#print axioms Kasumi.PressureExact.next_visit
#print axioms Kasumi.PressureExact.visit_eq
#print axioms Kasumi.PressureExact.visit_root
#print axioms Kasumi.PressureExact.gate_visit
#print axioms Kasumi.PressureExact.bill_contact
#print axioms Kasumi.PressureExact.inspect_bill
