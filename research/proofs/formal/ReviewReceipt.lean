import ReviewRational

/-! Supply the tightened heat interval to the same constrained six-component
estimator. The solver-only improvement does not scale the pressure error. -/
noncomputable section
namespace Kasumi.InstrumentReview
open BuriedFV BuriedFV.Method PressureBox

variable (q : QInput) (P : List (Span ℚ)) (a b : ℚ) (n : ℕ)

def smallerReceipt : Receipt :=
  let o := PressureBox.run P a b
  let t := 4*q.steps.sum
  let z := smallerHeat q n
  let d := qUncertainty q z
  let e := tuneEnergy d (t*o.load-t*((a+b)/2))
  let u := qTerms q z (t*o.heat) (t*(o.load+3*q.count))
  let r := t*o.radius
  let l := t*((b-a)/2)
  ⟨shiftQ u e,n,z,d,e,r,l,max r (l+d)⟩

def qMiddle :=
  let y := smallerHeat q n
  q.count * ((y.lower+y.upper)/2)

variable (i : Issuable q P a b) (hn : 1 ≤ n)

theorem inside_energy (hv : validInput q = true) (h : 1 ≤ n) :
    |q.count*changeExact (asRange q hv) (qSteps q).sum - (qMiddle q n:ℝ)| ≤
      (qUncertainty q (smallerHeat q n):ℝ) := by
  obtain ⟨l,u⟩ := bracketed q hv h
  simp only [qMiddle,qUncertainty]
  push_cast
  have hc : 0 ≤ (q.count:ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left l hc,mul_le_mul_of_nonneg_left u hc]

theorem receipt_bound :
    let o := smallerReceipt q P a b n
    (o.bound:ℝ)=robustRadius (boxes P) (a:ℝ) b (qSteps q).sum o.solver := by
  simp [smallerReceipt,robustRadius,(run_eq P a b).2.1,qSteps]

theorem receipt_offset :
    let o := smallerReceipt q P a b n
    (o.shift:ℝ)=offsetEnergy (boxes P) (a:ℝ) b (qSteps q).sum o.solver := by
  simp [smallerReceipt,offsetEnergy,midpointSum,tuneQ,(run_eq P a b).2.2.1,qSteps]

include i
theorem receipt_eq :
    let o := smallerReceipt q P a b n
    asTerms o.estimate=adjusted (boxes P) (a:ℝ) b (asRange q i.valid) (qSteps q)
      (qMiddle q n) o.solver := by
  let u := PressureBox.run P a b
  let z := smallerReceipt q P a b n
  let t := 4*q.steps.sum
  change asTerms (shiftQ (qTerms q (smallerHeat q n) (t*u.heat) (t*(u.load+3*q.count))) z.shift) = _
  rw [moveQ,show (z.shift:ℝ)=_ from receipt_offset q P a b n]
  obtain ⟨_,_,h₁,h₂⟩ := smaller_eq q i.valid n
  dsimp only [u,t]
  simp only [asTerms,qTerms,qMiddle]
  push_cast
  rw [h₁,h₂,(run_eq P a b).2.2.1,(run_eq P a b).2.2.2.1]
  simp only [vary,adjusted,sheet,bestSheet,i.n,timeError,iterError,qSteps]
  congr 1 <;> ring

include hn
theorem certified_receipt :
    let o := smallerReceipt q P a b n
    let A := asRange q i.valid
    let τ := qSteps q
    let B := boxes P
    let V : ℝ := qMiddle q n
    let u := asTerms o.estimate
    compatible B a b A τ V o.solver u ∧ robust B a b A τ V o.solver u o.bound ∧
    (∀ v w, compatible B a b A τ V o.solver v → robust B a b A τ V o.solver v w → (o.bound:ℝ)≤w) ∧
    protects B a b A τ u o.bound ∧
    closeSum u = q.count*changeU A predictor τ := by
  let o := smallerReceipt q P a b n
  let A := asRange q i.valid
  have he := inside_energy q n i.valid hn
  have he' : (0:ℝ)≤o.solver := (abs_nonneg _).trans he
  have ht := (allowed_time (qSchedule q i.valid)).1
  have ha := adjusted_possible i.range A ht (qMiddle q n) he'
  have hb := adjusted_bound i.range A ht (qMiddle q n) he' le_rfl
  dsimp only
  rw [receipt_eq q P a b n i,receipt_bound q P a b n]
  refine ⟨ha,hb,fun _ _ hc hg => tube_lower i.range ht hc hg,genuine hb ?_,?_⟩
  · rw [i.n]
    exact he
  rw [adjusted_closes,i.n]

theorem genuine_six (D α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (B : ℝ → ℝ) (y : ℝ) :
    let o := smallerReceipt q P a b n
    ∀ X (hx : X∈Domain (boxes P) (a:ℝ) (b:ℝ)),
      Within o.bound (exactTerms D α L hL B y (trainOf i.subs hx) (qSteps q))
        (asTerms o.estimate) :=
  (protects_iff D α L hL B y i.subs (qSchedule q i.valid)).mp
    (certified_receipt q P a b n i hn).2.2.2.1

omit i hn in
theorem impact {r l d u : ℚ} (hr : l ≤ r) (hp : 0 ≤ d) (hu : 201*u < 2*d) :
    max r (l+u) ≤ max r (l+d) ∧ 201*(max r (l+u)-r) ≤ 2*(max r (l+d)-r) := by
  have h1 : u ≤ d := by linarith only [hu,hp]
  refine ⟨max_le_max le_rfl (add_le_add le_rfl h1),?_⟩
  have hl : r ≤ max r (l+d) := le_max_left _ _
  have hh : l+d ≤ max r (l+d) := le_max_right _ _
  rcases le_total r (l+u) with h|h
  · rw [max_eq_right h]
    linarith only [hu,hr,hh]
  rw [max_eq_left h]
  linarith only [hl]

theorem comparison (ht : 0 < q.steps.sum) :
    let u := smallerReceipt q P a b n
    let v := receipt q P a b n
    201*u.solver < 2*v.solver ∧ u.bound ≤ v.bound ∧
    (201*(u.bound-u.exactRisk) ≤ 2*(v.bound-v.exactRisk)) := by
  have hu := (reduced_cost q i.valid hn ht).1
  have hr := (solver_cost q P a b i n).2.1
  have hp := (solver_cost q P a b i n).1
  simp only [smallerReceipt,receipt,issue,costAt] at hu hr hp ⊢
  exact ⟨hu,impact hr hp hu⟩

end Kasumi.InstrumentReview
#print axioms Kasumi.InstrumentReview.inside_energy
#print axioms Kasumi.InstrumentReview.receipt_bound
#print axioms Kasumi.InstrumentReview.receipt_offset
#print axioms Kasumi.InstrumentReview.receipt_eq
#print axioms Kasumi.InstrumentReview.certified_receipt
#print axioms Kasumi.InstrumentReview.genuine_six
#print axioms Kasumi.InstrumentReview.impact
#print axioms Kasumi.InstrumentReview.comparison
