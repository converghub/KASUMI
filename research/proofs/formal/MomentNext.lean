import MomentShift

/-! The first power sum beyond the degree is determined by the last signed moment and the common mean. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {xs ys : List ℝ} (hn : 2≤N) (hs : xs.length=N) (ht : ys.length=N)
    (hm : ∀ i, i<N → negatives xs i=negatives ys i)

theorem coeff_one (xs : List ℝ) : coeffs xs 1 = -negatives xs 1 := by
  have h := newton xs 1
  simp [convolution,coefficient_zero] at h
  linarith

include hm
theorem earlier (i : ℕ) (hi : i<N) : coeffs xs i=coeffs ys i := by
  have hh : ∀ j ≤ i, negatives xs j = negatives xs j := fun _ _ => rfl
  rw [←table_exact xs i hh i le_rfl,table_exact ys i (fun j hj => hm j (hj.trans_lt hi)) i le_rfl]

include hn
theorem at_degree : N*(coeffs xs N-coeffs ys N)= -(negatives xs N-negatives ys N) := by
  have he := congrArg₂ (fun x y : ℝ => x-y) (newton xs N) (newton ys N)
  dsimp only at he
  rw [convolution,convolution,←sum_sub_distrib,sum_eq_single 0] at he
  · rw [coefficient_zero,coefficient_zero,Nat.sub_zero] at he
    linarith only [he]
  · intro i hi hh
    have hv := mem_range.mp hi
    rw [earlier hm i hv,hm (N-i) (by omega),sub_self]
  exact fun h => (h (mem_range.mpr (by omega))).elim

include hs ht
theorem after_degree : negatives xs (N+1)-negatives ys (N+1)=
    (negatives xs N-negatives ys N)*negatives xs 1-
    negatives xs 1*(coeffs xs N-coeffs ys N) := by
  have he := congrArg₂ (fun x y : ℝ => x-y) (newton xs (N+1)) (newton ys (N+1))
  dsimp only at he
  rw [above xs _ (by omega),above ys _ (by omega),convolution,convolution,←sum_sub_distrib,
    sum_range_succ',←Nat.sub_add_cancel (show 1≤N by omega),sum_range_succ,sum_eq_single 0] at he
  · have hv : 1<N := by omega
    simp only [zero_add,Nat.sub_zero,Nat.add_sub_cancel_left,Nat.add_sub_cancel,
      coefficient_zero,←earlier hm _ hv,coeff_one,←hm 1 hv] at he
    simp only [Nat.sub_add_cancel hv.le] at he
    linarith only [he]
  · intro i hi hh
    have hv := mem_range.mp hi
    rw [earlier hm (i+1) (by omega),hm _ (by omega),sub_self]
  exact fun h => (h (mem_range.mpr (by omega))).elim

theorem beyond :
    N*(negatives xs (N+1)-negatives ys (N+1)) =
      ((N:ℝ)+1)*negatives xs 1*(negatives xs N-negatives ys N) := by
  rw [after_degree hn hs ht hm]
  linear_combination -negatives xs 1*at_degree hn hm

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.coeff_one
#print axioms Kasumi.Buried.Moment.earlier
#print axioms Kasumi.Buried.Moment.at_degree
#print axioms Kasumi.Buried.Moment.after_degree
#print axioms Kasumi.Buried.Moment.beyond
