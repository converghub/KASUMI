import BalancedCentered

/-! Split the two Newton recurrences symmetrically, so the overlap at N=2 requires no distinct-root or separate-case argument. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

variable {xs ys : List ℝ}

theorem two_coeff (xs : List ℝ) : 2*coeffs xs 2 = negatives xs 1^2-negatives xs 2 := by
  have h := newton xs 2
  simp only [convolution,sum_range_succ,Finset.sum_range_zero,zero_add,coefficient_zero,
    Nat.sub_zero,Nat.reduceSub,coeff_one,mul_one,Nat.cast_ofNat] at h
  linarith only [h]

variable (hn : 2≤N) (hs : xs.length=N) (ht : ys.length=N)
    (hm : ∀ i, i<N → negatives xs i=negatives ys i)

include hn hm
theorem first_three (zs : List ℝ) :
    convolution (negatives xs) (coeffs zs) (N+2) -
      convolution (negatives ys) (coeffs zs) (N+2) =
    (negatives xs (N+2)-negatives ys (N+2))+
      (negatives xs (N+1)-negatives ys (N+1))*coeffs zs 1+
      (negatives xs N-negatives ys N)*coeffs zs 2 := by
  let h := fun i => (negatives xs (N+2-i)-negatives ys (N+2-i))*coeffs zs i
  have he : (∑ i∈Finset.range (N+2), h i)=∑ i∈Finset.range 3, h i := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : 3≤N+2))
    intro i _ hi
    rw [Finset.mem_range] at hi
    unfold h
    rw [hm (N+2-i) (by omega),sub_self,zero_mul]
  rw [convolution,convolution,←Finset.sum_sub_distrib]
  simp only [←sub_mul]
  rw [he]
  simp only [h,sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,Nat.add_sub_cancel,
    Nat.add_succ_sub_one,coefficient_zero,mul_one]

include hs ht
omit hn in
theorem one_coeff (f : ℕ → ℝ) :
    convolution f (coeffs xs) (N+2)-convolution f (coeffs ys) (N+2) =
      f 2*(coeffs xs N-coeffs ys N) := by
  rw [convolution,convolution,←Finset.sum_sub_distrib,sum_eq_single N]
  · rw [Nat.add_sub_cancel_left,mul_sub]
  · intro i _ h
    rcases lt_or_gt_of_ne h with h₁|h₁
    · rw [earlier hm _ h₁,sub_self]
    rw [above xs _ (by omega),above ys _ (by omega),sub_self]
  exact fun h => (h (Finset.mem_range.mpr (by omega))).elim

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.two_coeff
#print axioms Kasumi.Buried.Moment.Balanced.first_three
#print axioms Kasumi.Buried.Moment.Balanced.one_coeff
