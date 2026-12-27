import FiniteWidthStep

/-! The one-step difference map removes exactly one leading power. Its kernel consists only of constants. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem diagonal (p : ℝ[X]) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), p.coeff i * (i.choose n:ℝ))=p.coeff n := by
  rw [Finset.sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
  · simp
  intro i hi h
  have h₁ := mem_range.mp hi
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

theorem jump_lower (h : p.natDegree≤n+1) :
    (jump p).natDegree≤n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [jump_coeff (h.trans hj),diagonal,sub_self]

theorem jump_top (h : p.natDegree≤n+1) :
    (jump p).coeff n=p.coeff (n+1)*(n+1:ℝ) := by
  rw [jump_coeff h,Finset.sum_range_succ,diagonal,Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one]
  ring

theorem jump_row (h : p.natDegree ≤ N) (hi : i<N) :
    (jump p).coeff i = p.coeff (i+1) * (i+1:ℝ) +
      ∑ j ∈ Finset.range (N-(i+1)), p.coeff (i+2+j) * ((i+2+j).choose i:ℝ) := by
  rw [jump_coeff h]
  have e : N+1=(i+1+1)+(N-(i+1)) := by omega
  rw [e,Finset.sum_range_add,Finset.sum_range_succ,diagonal,Nat.choose_succ_self_right,
    Nat.cast_add,Nat.cast_one]
  ring

theorem lose_top (h : p.natDegree ≤ n+1) (h₁ : p.coeff (n+1)=0) : p.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rcases (show n+1≤j from hj).eq_or_lt with he|he
  · rwa [←he]
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt he)

theorem rigid_step (h : jump p=0) : p=C (p.eval 0) := by
  have h₀ : p.natDegree≤0 := by
    generalize he : p.natDegree = m
    cases m with
    | zero => exact le_rfl
    | succ n =>
      have hu := jump_top he.le
      rw [h,coeff_zero] at hu
      have hz := lose_top he.le (Or.resolve_right (mul_eq_zero.mp hu.symm) (by positivity))
      omega
  conv_lhs => rw [polynomial_sum h₀]
  simp [coeff_zero_eq_eval_zero]

theorem uniquely (h : jump p=jump q) :
    ∃ c : ℝ, p=q+C c := by
  have hd : jump (p-q)=0 := by
    rw [jump,sub_comp]
    unfold jump at h
    linear_combination h
  exact ⟨_,by rw [add_comm];exact (sub_eq_iff_eq_add.mp (rigid_step hd))⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.diagonal
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.jump_lower
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.jump_top
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.jump_row
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.lose_top
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rigid_step
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.uniquely
