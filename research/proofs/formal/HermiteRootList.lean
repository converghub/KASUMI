import HermiteExpansion

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
open Polynomial
open scoped Polynomial
variable {N : ℕ} {v : ℕ → ℝ} {xs : List ℂ}

def monicProd : List ℂ → ℂ[X]
  | [] => 1
  | p::ps => (X-C p)*monicProd ps

variable (xs : List ℂ)

theorem mp_monic : (monicProd xs).Monic := by
  induction xs with
  | nil => exact monic_one
  | cons p xs ih => exact (monic_X_sub_C p).mul ih

theorem mp_degree : (monicProd xs).natDegree = xs.length := by
  induction xs with
  | nil => simp [monicProd]
  | cons p xs ih =>
    rw [monicProd,natDegree_mul (X_sub_C_ne_zero _) (mp_monic xs).ne_zero,
      natDegree_X_sub_C,ih,List.length_cons,add_comm]

theorem mp_list :
    monicProd xs = ((xs : Multiset ℂ).map (fun p => X - C p)).prod := by
  induction xs <;> simp_all [monicProd]

theorem mp_eval (x : ℂ) : (monicProd xs).eval x = 0 ↔ x ∈ xs := by
  induction xs with
  | nil => simp [monicProd]
  | cons p xs ih => simp [monicProd,mul_eq_zero,ih,sub_eq_zero]



theorem multiply (p : ℂ) :
    monicProd (p::xs) = X*monicProd xs + C (-p)*monicProd xs := by
  rw [monicProd,map_neg]; ring

theorem left_shift (k : ℕ) (hk : k ≤ xs.length)
    (he : ∀ j ≤ xs.length, (monicProd xs).coeff (xs.length-j) = coef xs j) :
    (X*monicProd xs).coeff (xs.length-k) = coef xs (k+1) := by
  rcases hk.eq_or_lt with h|h
  · rw [h,Nat.sub_self,coeff_X_mul_zero,above _ _ (by omega)]
  rw [show xs.length-k=xs.length-(k+1)+1 by omega,coeff_X_mul,he _ (by omega)]

theorem reverse_coeff (k : ℕ) (hk : k ≤ xs.length) :
    (monicProd xs).coeff (xs.length-k) = coef xs k := by
  induction xs generalizing k with
  | nil =>
    rw [List.length_nil] at hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp [monicProd,coef]
  | cons p xs ih =>
    cases k with
    | zero =>
      rw [Nat.sub_zero,←mp_degree,coef_zero]
      exact (mp_monic _).coeff_natDegree
    | succ k =>
      rw [List.length_cons] at hk
      have he := Nat.le_of_succ_le_succ hk
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub,multiply,coeff_add,
        coeff_C_mul,left_shift _ k he ih,ih _ he,coef]

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.mp_monic
#print axioms Kasumi.Buried.Hermite.mp_degree
#print axioms Kasumi.Buried.Hermite.mp_list
#print axioms Kasumi.Buried.Hermite.mp_eval
#print axioms Kasumi.Buried.Hermite.multiply
#print axioms Kasumi.Buried.Hermite.left_shift
#print axioms Kasumi.Buried.Hermite.reverse_coeff
