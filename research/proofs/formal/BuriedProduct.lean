import BuriedThreshold
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial

def loc (p : ℝ) := -(p+3)
def prodP : List ℝ → ℝ[X]
  | [] => 1
  | p::xs => (X-C (loc p))*prodP xs

def radical (R : Finset ℝ) := ∏ p ∈ R, (X-C p)
variable (xs : List ℝ) (R : Finset ℝ)

theorem prod_monic : (prodP xs).Monic := by
  induction xs with
  | nil => exact monic_one
  | cons p xs ih => exact (monic_X_sub_C (loc p)).mul ih

theorem prod_degree : (prodP xs).natDegree = xs.length := by
  induction xs with
  | nil => simp [prodP]
  | cons p xs ih =>
    rw [prodP,natDegree_mul (X_sub_C_ne_zero _) (prod_monic xs).ne_zero,
      natDegree_X_sub_C,ih,List.length_cons,add_comm]

theorem prod_origin (z : ℝ) : (prodP xs).eval z = 0 ↔ ∃ p ∈ xs, loc p = z := by
  induction xs with
  | nil => simp [prodP]
  | cons p xs ih =>
    rw [prodP,eval_mul,mul_eq_zero,ih,eval_sub,eval_X,eval_C,sub_eq_zero]
    simp only [List.mem_cons]
    aesop

theorem radical_monic : (radical R).Monic := monic_prod_X_sub_C id R

theorem radical_degree : (radical R).natDegree = R.card := by
  rw [radical,natDegree_prod _ _ (fun _ _ => X_sub_C_ne_zero _)]
  simp [natDegree_X_sub_C]

theorem contains {r : ℝ} (hr : r ∈ R) : X-C r ∣ radical R :=
  dvd_prod_of_mem (fun p => (X-C p : ℝ[X])) hr

theorem common_factor (h : ∀ p ∈ xs, loc p ∈ R) :
    prodP xs ∣ radical R * derivative (prodP xs) := by
  induction xs with
  | nil => simp [prodP]
  | cons p xs ih =>
    rw [prodP,derivative_mul,derivative_X_sub_C,one_mul,mul_add]
    apply dvd_add
    · exact mul_dvd_mul (contains R (h _ List.mem_cons_self)) dvd_rfl
    rw [mul_left_comm]
    exact mul_dvd_mul dvd_rfl (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.prod_monic
#print axioms Kasumi.Buried.Extremal.prod_degree
#print axioms Kasumi.Buried.Extremal.prod_origin
#print axioms Kasumi.Buried.Extremal.radical_monic
#print axioms Kasumi.Buried.Extremal.radical_degree
#print axioms Kasumi.Buried.Extremal.contains
#print axioms Kasumi.Buried.Extremal.common_factor
