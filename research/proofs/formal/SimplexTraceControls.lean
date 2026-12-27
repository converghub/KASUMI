import SimplexQuadraticControl

/-! Ordered Bernstein products for a face flux of degree d+1. Applying
one common integer offset adds the constant trace of the RT increment.
The potential has identically vanishing normal component. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]


variable {A : Type} [Fintype A] [DecidableEq A]

def traceWeight (w : A → Side I) (x : Pt I) := ∏ j, bary (w j) x
def traceBlend (h : (A → Side I) → ℤ) (x : Pt I) :=
  ∑ w, traceWeight w x * (h w : ℝ)
def traceNet (c σ : ℤ) (h : (A → Side I) → ℤ) (w : A → Side I) :=
  c + σ * grouped h w

omit [DecidableEq I] [DecidableEq A] in
theorem trace_nonnegative {x : Pt I} (hx : Inside x) (w : A → Side I) :
    0 ≤ traceWeight w x := prod_nonneg (fun j _ => bary_nonneg hx (w j))

omit [DecidableEq I] in
theorem trace_unity (x : Pt I) : ∑ w : A → Side I, traceWeight w x = 1 := by
  have h := Fintype.prod_sum (fun (_ : A) (v : Side I) => bary v x)
  simpa only [bary_sum,prod_const_one] using h.symm

theorem trace_permute {u w : A → Side I} (h : u ∈ orbitWords w) (x : Pt I) :
    traceWeight u x = traceWeight w x := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp h
  exact Equiv.prod_comp σ (fun i => bary (w i) x)

theorem trace_group (h : (A → Side I) → ℤ) (x : Pt I) :
    traceBlend (grouped h) x = fact (Fintype.card A) * traceBlend h x := by
  have ht (w : A → Side I) : (grouped h w : ℝ) =
      fact (Fintype.card A) * orbitMean (fun v => (h v : ℝ)) w := by
    simp [grouped,multiply_orbit]
  unfold traceBlend
  rw [← invariant_average (fun v => (h v : ℝ)) (fun w => traceWeight w x)
    (fun hv => trace_permute hv x),mul_sum]
  exact sum_congr rfl fun w _ => by rw [ht,mul_left_comm]

theorem trace_net (c σ : ℤ) (h : (A → Side I) → ℤ) (x : Pt I) :
    traceBlend (traceNet c σ h) x =
      c + σ * (fact (Fintype.card A) * traceBlend h x) := by
  rw [← trace_group]
  simp only [traceBlend,traceNet,Int.cast_add,Int.cast_mul,mul_add,sum_add_distrib,
    ← sum_mul,trace_unity,one_mul,mul_sum]
  exact congrArg ((c : ℝ) + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

omit [Fintype I] in
theorem trace_symmetric (c σ : ℤ) (h : (A → Side I) → ℤ) {u w : A → Side I}
    (hu : u ∈ orbitWords w) : traceNet c σ h u = traceNet c σ h w := by
  rw [traceNet,traceNet,grouped,grouped,multiplicity,multiplicity,orbit_same hu]

omit [DecidableEq I] in
theorem trace_inward (h : (A → Side I) → ℤ) {x : Pt I} (hx : Inside x) :
    max 0 (-traceBlend h x) ≤ traceBlend (fun w => max 0 (-h w)) x := by
  apply max_le
  · exact sum_nonneg (fun w _ => mul_nonneg (trace_nonnegative hx _) (by
      exact_mod_cast (le_max_left (0:ℤ) (-h w))))
  · rw [traceBlend,← sum_neg_distrib]
    refine sum_le_sum fun w _ => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right (0:ℤ) (-h w))
      (trace_nonnegative hx _)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.trace_nonnegative
#print axioms Kasumi.Simplex.trace_unity
#print axioms Kasumi.Simplex.trace_permute
#print axioms Kasumi.Simplex.trace_group
#print axioms Kasumi.Simplex.trace_net
#print axioms Kasumi.Simplex.trace_symmetric
#print axioms Kasumi.Simplex.trace_inward
