import ImpactMinimax

/-! The fixed-path allocation has no numerical variation when the
hidden gas is changed. If only the stopped path is retained the two
residual bounds enter the coupled information guarantee. -/
noncomputable section
namespace Kasumi.Impact.Inference
open Coupled Film Shot CompareFV FaceHeat

variable {o : Shot} {B : Bench o} {a b : Fluid} {I : Type}
  (d : Setup) (E : Study B) (p : I → o.Probe)

def firstFive (c : Fin 8 → ℝ) : Fin 5 → ℝ := ![c 0,c 1,c 2,c 3,c 4]

def cost (c : Fin 8 → ℝ) (β : ℝ) :=
  coefficient E (whole E (firstFive c) β)

theorem formula (c : Fin 8 → ℝ) (β : ℝ) :
    cost E c β = (c 0-β)*(4*(-E.start)) := by
  change (c 0-β)*Echo.incidentWeight o E.start ones = _
  rw [Echo.weight_one _ E.early]

variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  (M : Scheme C F P A) (q : ℝ → State C P A) (t : ℕ → ℝ)
  (v z : ℕ → State C P A) (N : ℕ)

def answer (c : Fin 8 → ℝ) (β : ℝ) : Target o :=
  fun _ ha =>
    let m := Solution.ledger d (E.run ha)
    let x := Balance.allocation M q t v z N E.start E.finish m
    (∑ i, c i*x i) + β*m.work

theorem score_eq (c : Fin 8 → ℝ) (β : ℝ) (ha : Fits o a) :
    let x := Balance.allocation M q t v z N E.start E.finish (Solution.ledger d (E.run ha))
    answer d E M q t v z N c β a ha =
      score (value d E ha (whole E (firstFive c) β)) (c 5) (c 6) (c 7) (x 5) (x 6) (x 7) := by
  intro x
  simp only [answer,score,value,reversibleTotal,whole,if_true,Fin.sum_univ_eight,Fin.sum_univ_five,
    Solution.totals d (E.run ha) (E.valid ha)]
  let m := Solution.ledger d (E.run ha)
  change c 0*m.front+c 1*m.drag+c 2*m.fluid+c 3*m.solid+c 4*m.slip+
    c 5*x 5+c 6*x 6+c 7*x 7+β*m.work =
    c 0*m.front+c 1*m.drag+c 2*m.fluid+c 3*m.solid+c 4*m.slip+β*m.work+
    (c 5*x 5+c 6*x 6+c 7*x 7)
  ring

theorem fixed_errors (ha : Fits o a) (hb : Fits o b) :
    let x := Balance.allocation M q t v z N E.start E.finish (Solution.ledger d (E.run ha))
    let y := Balance.allocation M q t v z N E.start E.finish (Solution.ledger d (E.run hb))
    x 5 = y 5 ∧ x 6 = y 6 ∧ x 7 = y 7 := by
  have fixed (m n : Balance.Ledger) (hf : m.first = n.first) (hl : m.last = n.last) :
      let x := Balance.allocation M q t v z N E.start E.finish m
      let y := Balance.allocation M q t v z N E.start E.finish n
      x 5 = y 5 ∧ x 6 = y 6 ∧ x 7 = y 7 := by
    refine ⟨?_,rfl,rfl⟩
    change CompareFV.semivalue M q E.start E.finish - (m.last - m.first) =
      CompareFV.semivalue M q E.start E.finish - (n.last - n.first)
    rw [hf,hl]
  obtain ⟨h,g,_⟩ := same_balance d E ha hb
  exact fixed _ _ h g

theorem direction_eight (c : Fin 8 → ℝ) (β : ℝ) :
    Direction (answer d E M q t v z N c β) (cost E c β) := by
  intro a b ha hb
  obtain ⟨p,h,k⟩ := fixed_errors d E M q t v z N ha hb
  rw [score_eq,score_eq,score,score,p,h,k,add_sub_add_right_eq_sub]
  exact rank_one d E ha hb _

theorem fixed_path_price (c : Fin 8 → ℝ) (β e : ℝ) :
    Resolved d E p (answer d E M q t v z N c β) e ↔
      |cost E c β| * o.radius ≤ e ∨ ∃ i, |cost E c β| * o.risk (p i) ≤ e :=
  price d E p (direction_eight d E M q t v z N c β)

end Kasumi.Impact.Inference
#print axioms Kasumi.Impact.Inference.formula
#print axioms Kasumi.Impact.Inference.score_eq
#print axioms Kasumi.Impact.Inference.fixed_errors
#print axioms Kasumi.Impact.Inference.direction_eight
#print axioms Kasumi.Impact.Inference.fixed_path_price
