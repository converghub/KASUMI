import BoxPowerSearch

/-! The faster implementation returns exactly the same record as the linear search. An empty result on valid data is an impossibility certificate for this enclosure family. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

open BuriedFV

def useCandidate (q : QInput) (a b : ℚ) (o : Output) (y : ℚ) : Receipt :=
  let n := candidate q y
  let first := issue q a b o n
  if first.solver ≤ y then first else issue q a b o (n+1)

def shortReceipt (q : QInput) (P : List (Span ℚ)) (a b ε : ℚ) : Option Receipt :=
  if permitted q P a b && decide (0≤ε) then
    let o := run P a b
    let y := budget q a b o ε
    if 0<y then some (useCandidate q a b o y)
    else if costAt q 0 ≤ y then some (issue q a b o 0)
    else none
  else none

variable (q : QInput) (P : List (Span ℚ)) (a b ε : ℚ) (o : Output)

theorem candidate_eq (hv : validInput q=true) (hy : 0<budget q a b o ε) :
    useCandidate q a b o (budget q a b o ε)=issue q a b o (order q a b o ε) := by
  let y := budget q a b o ε
  let n := candidate q y
  let k := order q a b o ε
  obtain ⟨_,_,he,hu⟩ := two_orders q hv y hy
  obtain ⟨_,hb,hf⟩ := first_order q a b hv hy
  have hn : n≤k := le_of_not_gt (fun h => not_le.mpr (he k h) hb)
  have hk : k≤n+1 := by
    apply le_of_not_gt
    intro h
    have hm := hf (n+1) h
    change 12*costAt q (n+1)≤y at hu
    change y<costAt q (n+1) at hm
    linarith only [hu,hm,show 0<y from hy]
  unfold useCandidate
  dsimp only
  split
  · next h =>
      have hh : costAt q n≤y := h
      have heq : n=k := hn.antisymm (le_of_not_gt fun h => not_le.mpr (hf n h) hh)
      exact congrArg (issue q a b o) heq
  next h =>
    have hh : ¬costAt q n≤y := h
    have heq : n+1=k := le_antisymm (Nat.succ_le_of_lt (hn.lt_of_ne (by
      intro hnk
      exact hh (hnk.symm ▸ (show costAt q k≤y from hb))))) hk
    exact congrArg (issue q a b o) heq

theorem short_eq : shortReceipt q P a b ε=selectReceipt q P a b ε := by
  simp only [shortReceipt,selectReceipt,Bool.and_eq_true,decide_eq_true_eq,permit]
  split
  · next h =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,permit] at h
      split
      · next hy => rw [candidate_eq _ _ _ _ _ h.1.valid hy]
      rfl
  rfl

theorem no_zero_budget (h : Issuable q P a b) (he : 0≤ε) :
    shortReceipt q P a b ε=none ↔
      ε=0 ∧ 0<q.steps.sum ∧ budget q a b (run P a b) ε=0 := by
  let o := run P a b
  let y := budget q a b o ε
  have hn : ε≤y := by
    dsimp only [y,budget,o]
    have hx := (solver_cost q P a b h 0).2.1
    simp only [receipt,issue] at hx
    linarith only [hx]
  have ht : 0≤q.steps.sum := List.sum_nonneg (of_decide_eq_true h.valid).2.2.2.1
  have hc : 0≤costAt q 0 := le_trans
    (mul_nonneg (by norm_num) (envelope_bounds q h.valid 0).1) (envelope_bounds q h.valid 0).2.1
  rw [short_eq]
  simp only [selectReceipt,Bool.and_eq_true,decide_eq_true_eq,permit,h,he,and_self,if_true]
  change (if 0<y then _ else if costAt q 0≤y then _ else _) = none ↔
    ε=0 ∧ 0<q.steps.sum ∧ y=0
  split
  · next hy => simp [hy.ne']
  next hy =>
    have hz := le_antisymm (le_of_not_gt hy) (he.trans hn)
    have heq := le_antisymm (hn.trans_eq hz) he
    simp only [hz,heq,le_iff_eq_or_lt,not_lt_of_ge hc,or_false,clock_exact q h.valid,
      true_and,and_true]
    split
    · next hs => simp [hs]
    next hs => simp [ht.lt_of_ne (Ne.symm hs)]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.candidate_eq
#print axioms Kasumi.PressureBox.short_eq
#print axioms Kasumi.PressureBox.no_zero_budget
