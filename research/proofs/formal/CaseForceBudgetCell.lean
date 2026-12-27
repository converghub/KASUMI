import CaseForceIEEEGrid

/-! The cell of any fixed finite binary64 value is an interval. The
description is order-theoretic, so that it also handles unequal gaps
at binade boundaries and the open or closed ends chosen by parity.
As in CaseForceIEEEGrid, only finite competitors are considered and
the two zero encodings stand for the same real value. -/
noncomputable section
namespace Kasumi.CaseForce.Budget
open Kasumi.CaseForce.Binary64

variable {a b x y z : ℝ}

theorem closer (h : |a-y| ≤ |a-z|) (direction : 0 ≤ (x-a)*(y-z)) :
    |x-y| ≤ |x-z| := by
  rw [← sq_le_sq] at h ⊢
  nlinarith only [h,direction]

theorem strictly_closer (h : |a-y| < |a-z|) (direction : 0 ≤ (x-a)*(y-z)) :
    |x-y| < |x-z| := by
  rw [← sq_lt_sq] at h ⊢
  nlinarith only [h,direction]

/-- For each competitor choose the endpoint that favors that competitor. -/
theorem from_endpoint (left : a ≤ x) (right : x ≤ b) (y z : ℝ) :
    0 ≤ (x-a)*(y-z) ∨ 0 ≤ (x-b)*(y-z) := by
  rcases le_total z y with hz | hz
  · exact .inl (mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr hz))
  exact .inr (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr right) (sub_nonpos.mpr hz))

theorem strict_interval (y : ℝ) : Set.OrdConnected {x | StrictRN x y} := by
  refine ⟨?_⟩
  intro a ha b hb x hx
  refine ⟨ha.1,?_⟩
  intro z hz hne
  rcases from_endpoint hx.1 hx.2 y z with h | h
  · exact strictly_closer (ha.2 z hz hne) h
  exact strictly_closer (hb.2 z hz hne) h

theorem nearest_interval (y : ℝ) : Set.OrdConnected {x | Nearest x y} := by
  refine ⟨?_⟩
  intro a ha b hb x hx
  refine ⟨ha.1,?_⟩
  intro z hz
  rcases from_endpoint hx.1 hx.2 y z with h | h
  · exact closer (ha.2 z hz) h
  exact closer (hb.2 z hz) h

/-- A competitor nearest at the interior point must also be nearest
at the endpoint favoring it. This transfers the parity requirement. -/
theorem competitor (h : Nearest a y) (hz : Nearest x z)
    (direction : 0 ≤ (x-a)*(y-z)) : Nearest a z := by
  have rev : 0 ≤ (a-x)*(z-y) := by
    rw [← neg_sub x a,← neg_sub y z,neg_mul_neg]
    exact direction
  exact ⟨hz.1,fun v hv => (closer (hz.2 y h.1) rev).trans (h.2 v hv)⟩

theorem even_interval (y : ℝ) : Set.OrdConnected {x | RoundEven x y} := by
  refine ⟨?_⟩
  intro a ha b hb x hx
  refine ⟨(nearest_interval y).out ha.1 hb.1 hx,?_⟩
  intro z hz hne
  rcases from_endpoint hx.1 hx.2 y z with h | h
  · exact ha.2 z (competitor ha.1 hz h) hne
  exact hb.2 z (competitor hb.1 hz h) hne

/-- The sign of the real input distinguishes the two underflow
destinations when the recovered value is zero. Exact zero takes
the positive encoding, as in a conversion from rational data. -/
def wordCell (y : ℝ) (negativeZero : Bool) : Set ℝ :=
  {x | RoundEven x y ∧ (y = 0 → (x < 0 ↔ negativeZero = true))}

theorem word_interval (y : ℝ) (negativeZero : Bool) :
    Set.OrdConnected (wordCell y negativeZero) := by
  refine ⟨?_⟩
  intro a ha b hb x hx
  refine ⟨(even_interval y).out ha.1 hb.1 hx,?_⟩
  intro hy
  exact ⟨fun h => (ha.2 hy).mp (hx.1.trans_lt h),
    fun h => hx.2.trans_lt ((hb.2 hy).mpr h)⟩

end Kasumi.CaseForce.Budget
#print axioms Kasumi.CaseForce.Budget.closer
#print axioms Kasumi.CaseForce.Budget.strictly_closer
#print axioms Kasumi.CaseForce.Budget.from_endpoint
#print axioms Kasumi.CaseForce.Budget.strict_interval
#print axioms Kasumi.CaseForce.Budget.nearest_interval
#print axioms Kasumi.CaseForce.Budget.competitor
#print axioms Kasumi.CaseForce.Budget.even_interval
#print axioms Kasumi.CaseForce.Budget.word_interval
