import SimplexTraceFlux

/-! A moment formula without relying on a particular enumeration of
the compressed Bernstein net. A word is counted once for each distinct
ordering and weighted by the factorials of the label counts. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]


variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def labelCount (w : A → Side I) (f : Side I) := (univ.filter (fun j => w j = f)).card
def traceUnits (f : Side I) (h : (A → Side I) → ℤ) :=
  ∑ w, h w * facetUnits f (labelCount w)

omit [Fintype I] [DecidableEq A] in
theorem count_zero (w : A → Side I) (f : Side I) :
    labelCount w f = 0 ↔ ∀ j, w j ≠ f := by
  simp [labelCount,filter_eq_empty_iff]

omit [DecidableEq A] in
theorem count_weight (w : A → Side I) : traceWeight w = baryMon (labelCount w) := by
  funext x
  rw [traceWeight,← prod_fiberwise univ w]
  refine prod_congr rfl fun f _ => ?_
  rw [labelCount,← prod_const]
  exact prod_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

omit [DecidableEq A] in
theorem count_total (w : A → Side I) : total (labelCount w) = Fintype.card A := by
  simpa [total,labelCount] using sum_card_fiberwise_eq_card_filter univ univ w

omit [DecidableEq A] in
theorem trace_degree (w : A → Side I) : Poly (Fintype.card A) (traceWeight w) := by
  rw [count_weight,← count_total w]
  exact poly_baryMon _

theorem trace_polynomial (h : (A → Side I) → ℤ) : Poly (Fintype.card A) (traceBlend h) := by
  have ht := poly_sum univ (p := fun w x => (h w : ℝ)*traceWeight w x)
    (fun w _ => (trace_degree w).scale _)
  unfold traceBlend
  simpa only [mul_comm (h _ : ℝ)] using ht

theorem trace_integral [Nonempty I] (R : Rule I n) (hn : Fintype.card I + 2 ≤ n)
    (ha : Fintype.card A ≤ Fintype.card I + 1) (f : Side I) (h : (A → Side I) → ℤ) :
    normalizedFace R f (traceBlend h) = (traceUnits f h : ℝ) := by
  have he : traceBlend h = fun x => ∑ w, (h w : ℝ) * baryMon (labelCount w) x := by
    funext x
    exact sum_congr rfl fun w _ => by rw [count_weight,mul_comm]
  rw [he,normalized_sum R f (fun w x => (h w : ℝ) * baryMon (labelCount w) x)]
  simp only [traceUnits,normalized_scale,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  exact sum_congr rfl fun w _ => congrArg ((h w : ℝ) * ·)
    (facet_normalized R hn f _ ((count_total w).le.trans ha))

omit [DecidableEq A] in
theorem omitted_words (f : Side I) (w : A → Side I) (h : ∃ j, w j = f) :
    facetUnits f (labelCount w) = 0 := by
  rw [facetUnits,if_neg (by rw [count_zero]; exact not_forall_not.mpr h)]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.count_zero
#print axioms Kasumi.Simplex.count_weight
#print axioms Kasumi.Simplex.count_total
#print axioms Kasumi.Simplex.trace_degree
#print axioms Kasumi.Simplex.trace_polynomial
#print axioms Kasumi.Simplex.trace_integral
#print axioms Kasumi.Simplex.omitted_words
