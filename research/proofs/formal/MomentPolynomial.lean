import MomentPeano

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem eval_sum (xs : List ℝ) (p : ℝ[X]) (h : p.natDegree≤N) :
    testSum xs (fun z => p.eval z)=∑ i ∈ Finset.range (N+1), p.coeff i*powers xs i := by
  induction xs with
  | nil => simp [testSum,powers]
  | cons x xs ih =>
    change p.eval x + testSum xs _=_
    rw [ih,eval_eq_sum_range' (show p.natDegree<N+1 by omega)]
    simp only [powers,testSum,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]

theorem test_polynomial (hp : Pair N S T) (p : ℝ[X]) (h : p.natDegree≤N) :
    testSum S.points (fun z => p.eval z)-testSum T.points (fun z => p.eval z) =
      p.coeff N*lastGap N S T := by
  rw [eval_sum _ _ h,eval_sum _ _ h,← Finset.sum_sub_distrib,Finset.sum_range_succ]
  have hv : ∀ i∈Finset.range N, p.coeff i*powers S.points i-p.coeff i*powers T.points i=0 := by
    intro i hi
    rw [hp.matches' _ (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)),sub_self]
  rw [Finset.sum_eq_zero hv,zero_add,lastGap,mul_sub]

theorem pinned (p : ℝ[X]) (h : p.natDegree<N) (x : ℝ) :
    ((X-C x)*p).natDegree ≤ N ∧ ((X-C x)*p).coeff N=p.coeff (N-1) := by
  refine ⟨(natDegree_mul_le ..).trans ?_,?_⟩
  · rw [natDegree_X_sub_C];omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt h,
    mul_zero,sub_zero]
  rfl

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.eval_sum
#print axioms Kasumi.Buried.Moment.test_polynomial
#print axioms Kasumi.Buried.Moment.pinned
