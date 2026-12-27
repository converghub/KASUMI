import HermiteRootList
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
open Polynomial
open scoped Polynomial
variable {N : ℕ} {v : ℕ → ℝ} {xs : List ℂ}

def series (N : ℕ) (v : ℕ → ℝ) : ℂ[X] :=
  ∑ j ∈ range (N+1), C ((v (N-j) : ℝ) : ℂ)*X^j

structure Normal (N : ℕ) (v : ℕ → ℝ) : Prop where
  leading : v 0 = 1
  stop : ∀ j, N < j → v j = 0

theorem series_coeff (j : ℕ) :
    (series N v).coeff j = if j ≤ N then ↑(v (N-j)) else 0 := by
  simp [series,finset_sum_coeff,coeff_C_mul_X_pow,Nat.lt_succ_iff]

theorem series_degree (h : Normal N v) :
    (series N v).natDegree = N ∧ (series N v).Monic := by
  have hm : (series N v).coeff N = 1 := by simp [series_coeff,h.leading]
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr
    (fun j hj => by simp [series_coeff,not_le.mpr hj])) (by rw [hm]; norm_num : (series N v).coeff N ≠ 0)
  exact ⟨hd,by rw [Monic,leadingCoeff,hd,hm]⟩

theorem series_conj (z : ℂ) :
    (series N v).eval (conj z) = conj ((series N v).eval z) := by
  simp [series,eval_finset_sum]

theorem complex_roots (h : Normal N v) :
    ∃ xs : List ℂ, xs.length=N ∧ (∀ j, coef xs j = (v j : ℂ)) ∧ ∀ z ∈ xs, conj z ∈ xs := by
  have ⟨hd,hm⟩ := series_degree h
  let ys := (series N v).roots.toList
  have hp : monicProd ys = series N v := by
    rw [mp_list,Multiset.coe_toList]
    exact (eq_prod_roots_of_monic_of_splits_id hm (IsAlgClosed.splits _)).symm
  have hl : ys.length=N := by rw [←mp_degree,hp,hd]
  refine ⟨ys,hl,?_,?_⟩
  · intro j
    rcases le_or_gt j N with hj|hj
    · have he := reverse_coeff ys j (hj.trans_eq hl.symm)
      rw [hp,hl,series_coeff,if_pos (Nat.sub_le _ _),Nat.sub_sub_self hj] at he
      exact he.symm
    rw [above ys _ (by omega),h.stop j hj,Complex.ofReal_zero]
  intro z hz
  rw [←mp_eval,hp,series_conj]
  rw [←mp_eval,hp] at hz
  rw [hz,map_zero]

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.series_coeff
#print axioms Kasumi.Buried.Hermite.series_degree
#print axioms Kasumi.Buried.Hermite.series_conj
#print axioms Kasumi.Buried.Hermite.complex_roots
