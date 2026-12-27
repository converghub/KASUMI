import ReviewAuto

/-! Retain the original valid order zero. This prevents an apparent increase
in order when even the loosest valid bracket was already satisfactory. -/
noncomputable section
namespace Kasumi.InstrumentReview
open BuriedFV PressureBox

variable (q : QInput) (P : List (Span ℚ)) (a b ε : ℚ)

def firstEnough (q : QInput) (y : ℚ) : Bool :=
  decide (6/7*powerBudget q 0≤y) && decide (costAt q 0≤y)

def hybridAt (n : ℕ) :=
  if n=0 then receipt q P a b 0 else smallerReceipt q P a b n

def hybrid : Option Receipt :=
  if permitted q P a b && decide (0≤ε) then
    let y := budget q a b (PressureBox.run P a b) ε
    if firstEnough q y then some (receipt q P a b 0) else automatic q P a b ε
  else none

variable (i : Issuable q P a b) (he : 0 ≤ ε)
include i
theorem first_iff (y : ℚ) : firstEnough q y = true ↔ costAt q 0 ≤ y := by
  simp only [firstEnough,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨(envelope_bounds q i.valid 0).2.1.trans h,h⟩⟩

theorem no_larger {n : ℕ} (hn : 1≤n) :
    (smallerReceipt q P a b n).bound ≤ (receipt q P a b n).bound := by
  have ht : 0 ≤ q.steps.sum := List.sum_nonneg (of_decide_eq_true i.valid).2.2.2.1
  rcases ht.eq_or_lt with h|h
  · have hs := zero_fee q i.valid h.symm hn
    have hl := (clock_exact q i.valid n).mpr h.symm
    simp only [smallerReceipt,receipt,issue,fee,costAt] at hs hl ⊢
    rw [hs,hl]
  exact (comparison q P a b n i hn h).2.1

include he
theorem choices :
    hybrid q P a b ε =
    if costAt q 0 ≤ budget q a b (PressureBox.run P a b) ε then some (receipt q P a b 0)
    else automatic q P a b ε := by
  have hgood := (permit q P a b).mpr i
  simp only [hybrid,hgood,he,decide_true,Bool.and_self,if_true,first_iff q P a b i]

theorem same_none : hybrid q P a b ε = none ↔ shortReceipt q P a b ε = none := by
  rw [choices q P a b ε i he]
  split
  · next h =>
    rw [no_zero_budget q P a b ε i he]
    refine ⟨fun e => by contradiction,?_⟩
    rintro ⟨_,ht,hb⟩
    have hm := (envelope_bounds q i.valid 0)
    have hh : costAt q 0 = 0 := by linarith only [hm.1,hm.2.1,h,hb]
    exact False.elim (ht.ne' ((clock_exact q i.valid 0).mp hh))
  exact same_failure q P a b ε i he

theorem earliest {u : Receipt} (h : hybrid q P a b ε = some u) :
    u.bound ≤ u.exactRisk+ε ∧
    ∀ j, j<u.order → (hybridAt q P a b j).exactRisk+ε < (hybridAt q P a b j).bound := by
  rw [choices q P a b ε i he] at h
  split at h
  · next hh =>
    cases h
    exact ⟨(goal_iff q a b 0 he).mpr hh,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  next hh =>
    obtain ⟨n,hn,rfl,h₁,h₂⟩ := automatic_ok q P a b ε i he h
    refine ⟨h₁,?_⟩
    intro j hj
    change j<n at hj
    by_cases hzero : j=0
    · subst j
      rw [hybridAt,if_pos rfl]
      exact lt_of_not_ge (fun he' => hh ((goal_iff q a b 0 he).mp he'))
    rw [hybridAt,if_neg hzero]
    exact h₂ j (by omega) hj

theorem never_later {u v : Receipt} (h : hybrid q P a b ε = some u)
    (g : shortReceipt q P a b ε = some v) : u.order ≤ v.order := by
  rw [short_eq] at g
  have old := minimal q P a b g
  have cost := old.meets
  rw [old.issued] at cost
  apply le_of_not_gt
  intro hgt
  have contradiction' := (earliest q P a b ε i he h).2 v.order hgt
  by_cases hzero : v.order = 0
  · rw [hzero] at cost contradiction'
    rw [hybridAt,if_pos rfl] at contradiction'
    exact not_lt.mpr cost contradiction'
  rw [hybridAt,if_neg hzero] at contradiction'
  have hb := no_larger q P a b i (n:=v.order) (by omega)
  have hr : (receipt q P a b v.order).exactRisk =
      (smallerReceipt q P a b v.order).exactRisk := by
    simp only [receipt,issue,smallerReceipt]
  rw [hr] at cost
  exact not_lt.mpr (hb.trans cost) contradiction'

theorem hybrid_six {u : Receipt} (h : hybrid q P a b ε = some u)
    (D α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (B : ℝ → ℝ) (y : ℝ) :
    ∀ X (hx : X∈Domain (boxes P) (a:ℝ) (b:ℝ)),
      Within u.bound (exactTerms D α L hL B y (trainOf i.subs hx) (qSteps q))
        (asTerms u.estimate) := by
  rw [choices q P a b ε i he] at h
  split at h
  · cases h
    exact six_device D α L hL B y q P a b i 0
  exact automatic_six q P a b ε i he h D α L hL B y

end Kasumi.InstrumentReview
#print axioms Kasumi.InstrumentReview.first_iff
#print axioms Kasumi.InstrumentReview.no_larger
#print axioms Kasumi.InstrumentReview.choices
#print axioms Kasumi.InstrumentReview.same_none
#print axioms Kasumi.InstrumentReview.earliest
#print axioms Kasumi.InstrumentReview.never_later
#print axioms Kasumi.InstrumentReview.hybrid_six
