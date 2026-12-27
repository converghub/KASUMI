import HermiteExpansion

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate

def moments (N : ℕ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => N
  | n+1 => -((n:ℝ)+1)*v (n+1)-∑ i ∈ range n, moments N v (n-i)*v (i+1)
termination_by j => j
decreasing_by omega

variable {N : ℕ} {v : ℕ → ℝ} {xs : List ℂ}

theorem trace_zero (xs : List ℂ) : tracePower xs 0 = xs.length := by
  induction xs <;> simp_all [tracePower,add_comm]

theorem trace_succ (xs : List ℂ) (n : ℕ) :
    tracePower xs (n+1) =
      -((n:ℂ)+1)*coef xs (n+1)-∑ i ∈ range n, tracePower xs (n-i)*coef xs (i+1) := by
  have ht := newton xs (n+1)
  rw [fold,sum_range_succ'] at ht
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,coef_zero,mul_one,Nat.cast_add,Nat.cast_one] at ht
  exact eq_sub_of_add_eq (by rw [add_comm]; exact ht)

theorem trace_exact (hx : xs.length = N) (he : ∀ j, coef xs j = (v j : ℂ)) (m : ℕ) :
    tracePower xs m = (moments N v m : ℂ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [trace_zero,hx,moments,Complex.ofReal_natCast]
    | succ n =>
      rw [moments,trace_succ,he]
      push_cast
      congr 1
      exact sum_congr rfl fun i _ => by rw [ih (n-i) (by omega),he]

theorem initial {w : ℕ → ℝ} (h : ∀ i < N, v i = w i) (j : ℕ) (hj : j < N) :
    moments N v j = moments N w j := by
  induction j using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [moments,moments]
    | succ n =>
      rw [moments,moments,h _ hj]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [h _ (by omega),ih (n-i) (by omega) (by omega)]

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.trace_zero
#print axioms Kasumi.Buried.Hermite.trace_succ
#print axioms Kasumi.Buried.Hermite.trace_exact
#print axioms Kasumi.Buried.Hermite.initial
