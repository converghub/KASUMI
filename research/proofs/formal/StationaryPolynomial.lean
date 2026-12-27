import StationaryRolle

/-! The multiplier of the objective may be zero. The equation has degree at most K+1, and its derivative always vanishes at −3. -/
noncomputable section
namespace Kasumi.Buried.Stationary

open Finset Polynomial
open scoped Polynomial

variable {K : ℕ} (w : Fin K → ℝ) (v : ℝ)

def combination : ℝ[X] :=
  ∑ i : Fin K, C (w i * ((i.val:ℝ)+1))*X^i.val

def equation := (X+C 3)^2*combination w-C v

theorem combination_coeff (i : Fin K) :
    (combination w).coeff i.val = w i * ((i.val:ℝ)+1) := by
  rw [combination,finset_sum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,if_neg (fun h => hj (Fin.ext h.symm))]
  exact fun h => (h (mem_univ i)).elim

theorem degree_limit (hK : 0 < K) :
    (equation w v).natDegree ≤ K+1 := by
  have hc : (combination w).natDegree ≤ K-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_sub_one_of_lt i.isLt
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
  · rw [natDegree_pow,natDegree_X_add_C]
    omega
  rw [natDegree_C]
  omega

theorem coefficient_faithful (h : (w,v) ≠ 0) : equation w v ≠ 0 := by
  intro he
  have ht := congrArg (eval (-3)) he
  have hv : v=0 := by
    simpa [equation] using ht
  rw [equation,hv,C_0,sub_zero] at he
  have hz : combination w = 0 := (mul_eq_zero.mp he).resolve_left
    (pow_ne_zero _ (X_add_C_ne_zero _))
  have hw : w = 0 := by
    funext i
    have hh := combination_coeff w i
    rw [hz,coeff_zero,eq_comm] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by positivity)
  exact h (Prod.ext hw hv)

theorem outside_stationary : eval (-3) (derivative (equation w v)) = 0 := by
  simp [equation,derivative_mul,derivative_pow]

theorem evaluate (p : ℝ) :
    eval p (equation w v) =
      (p+3)^2*(∑ i : Fin K, w i*(((i.val:ℝ)+1)*p^i.val))-v := by
  simp [equation,combination,eval_finset_sum,mul_assoc]

theorem pressure_count (U : Finset ℝ) (hK : 0 < K) (hn : (w,v) ≠ 0)
    (hu : ∀ p ∈ U, -3 < p ∧
      (∑ i : Fin K, w i*(((i.val:ℝ)+1)*p^i.val)) + v * (-((p+3)^2)⁻¹) = 0) :
    U.card ≤ K := by
  refine (counted_roots _ (-3) U (coefficient_faithful w v hn) (outside_stationary w v) ?_).trans
    (by have h := degree_limit w v hK; omega)
  intro p hp
  obtain ⟨hl,hs⟩ := hu p hp
  refine ⟨hl,?_⟩
  have hd : 0 < p+3 := by linarith
  rw [evaluate]
  field_simp at hs
  linarith only [hs]

end Kasumi.Buried.Stationary
#print axioms Kasumi.Buried.Stationary.combination_coeff
#print axioms Kasumi.Buried.Stationary.degree_limit
#print axioms Kasumi.Buried.Stationary.coefficient_faithful
#print axioms Kasumi.Buried.Stationary.outside_stationary
#print axioms Kasumi.Buried.Stationary.evaluate
#print axioms Kasumi.Buried.Stationary.pressure_count
