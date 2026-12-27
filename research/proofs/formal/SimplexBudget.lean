import SimplexModes

/-! A uniform velocity estimate using only corner Jacobians, a positive
determinant floor, inverse columns, and finite residual bounds. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ} {F u : Field I} {Z p : Scalar I} {x : Pt I} {j : I} {B l : ℝ}
  {δ η β : Side I → ℝ} {c d ε : Index I n → ℝ}

def speedBudget (l B : ℝ) (β : Side I → ℝ) (ε : Index I n → ℝ) :=
  (∑ f, β f * (fact (Fintype.card I-1) * (B/l))) +
    ∑ a, ε a * (B*modeCost a/l)

theorem faceGain_bound (hF : ∀ i, Poly 2 (F i)) (hx : Inside x) (hl : 0 < l)
    (hj : ∀ f, rowSize F j (knot f) ≤ B) (hz : l ≤ Z x) (f : Side I) :
    |faceGain F Z f j x| ≤ fact (Fintype.card I-1) * (B/l) := by
  rw [faceGain,abs_mul,abs_of_pos (fact_pos _)]
  have h := push_bound (v := ray f) hF hx hl hj hz zero_le_one (ray_unit hx f)
  rw [mul_one] at h
  exact mul_le_mul_of_nonneg_left h (fact_pos _).le

theorem sampleGain_bound (hF : ∀ i, Poly 2 (F i)) (hx : Inside x) (hl : 0 < l)
    (hj : ∀ f, rowSize F j (knot f) ≤ B) (hz : l ≤ Z x) (a : Index I n) :
    |sampleGain F Z a j x| ≤ B*modeCost a/l :=
  push_bound (v := bubble (sampleMode a)) hF hx hl hj hz (modeCost_pos a) (mode_bound hx a)

theorem budget_bound (hF : ∀ i, Poly 2 (F i)) (hx : Inside x) (hl : 0 < l)
    (hj : ∀ f, rowSize F j (knot f) ≤ B) (hz : l ≤ Z x)
    (hb : ∀ f, 0 ≤ β f) (hε : ∀ a, 0 ≤ ε a) :
    velocityRadius F Z β ε j x ≤ speedBudget l B β ε :=
  add_le_add (sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (faceGain_bound hF hx hl hj hz f) (hb f))
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sampleGain_bound hF hx hl hj hz a) (hε a))

theorem velocity_uniform (hn : n ≠ 0) (hF : ∀ i, Poly 2 (F i)) (hl : 0 < l)
    (hj : ∀ f, rowSize F j (knot f) ≤ B) (hz : ∀ y, Inside y → l ≤ Z y)
    (he : ∀ a, assembled d a = p (node a)) (hδ : ∀ f, |η f-δ f| ≤ β f)
    (hc : ∀ a, |sampleError p c a| ≤ ε a) (u : Field I) :
    ∀ y, Inside y →
      |transport F Z u η d j y - transport F Z u δ c j y| ≤ speedBudget l B β ε := by
  intro y hy
  exact (velocity_bound hn F u Z he hδ hc j y).trans
    (budget_bound hF hy hl hj (hz y hy) (fun f => (abs_nonneg _).trans (hδ f))
      (fun a => (abs_nonneg _).trans (hc a)))

end Kasumi.Simplex

#print axioms Kasumi.Simplex.faceGain_bound
#print axioms Kasumi.Simplex.sampleGain_bound
#print axioms Kasumi.Simplex.budget_bound
#print axioms Kasumi.Simplex.velocity_uniform
