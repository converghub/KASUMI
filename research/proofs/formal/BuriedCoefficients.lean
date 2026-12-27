import BuriedRigidity

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial

variable (xs : List ℝ)

theorem multiply (p : ℝ) :
    prodP (p::xs) = X*prodP xs + C (p+3)*prodP xs := by
  rw [prodP,loc,map_neg,sub_neg_eq_add,add_mul]

theorem left_shift (k : ℕ) (hk : k ≤ xs.length)
    (he : ∀ j ≤ xs.length, (prodP xs).coeff (xs.length-j) = coeffs xs j) :
    (X*prodP xs).coeff (xs.length-k) = coeffs xs (k+1) := by
  rcases hk.eq_or_lt with h|h
  · rw [h,Nat.sub_self,coeff_X_mul_zero,above _ _ (by omega)]
  rw [show xs.length-k=xs.length-(k+1)+1 by omega,coeff_X_mul,he _ (by omega)]

theorem reverse_coeff (k : ℕ) (hk : k ≤ xs.length) :
    (prodP xs).coeff (xs.length-k) = coeffs xs k := by
  induction xs generalizing k with
  | nil =>
    rw [List.length_nil] at hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp [prodP,coeffs]
  | cons p xs ih =>
    cases k with
    | zero =>
      rw [Nat.sub_zero,←prod_degree,coefficient_zero]
      exact (prod_monic _).coeff_natDegree
    | succ k =>
      rw [List.length_cons] at hk
      have he := Nat.le_of_succ_le_succ hk
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub,multiply,coeff_add,
        coeff_C_mul,left_shift _ k he ih,ih _ he,coeffs]

variable {a : Range} {N : ℕ} {S T : Train a}

theorem equal_coeff (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) {k : ℕ} (hk : 0 < k) :
    (prodP S.points).coeff k = (prodP T.points).coeff k := by
  by_cases hh : N ≤ k
  · exact match_top hs ht hh
  have he : ∀ j ≤ N-1, shiftPowers (powers S.points) j = negatives S.points j :=
    fun j _ => shift_exact _ _ (fun _ _ => rfl)
  have hf : ∀ j ≤ N-1, shiftPowers (powers S.points) j = negatives T.points j :=
    fun j hj => shift_exact _ _ (fun l hl => hm l (hl.trans hj))
  have h1 := reverse_coeff S.points (N-k) (by omega)
  have h2 := reverse_coeff T.points (N-k) (by omega)
  rw [hs,Nat.sub_sub_self (by omega)] at h1
  rw [ht,Nat.sub_sub_self (by omega)] at h2
  rw [h1,h2,←table_exact _ _ he (N-k) (by omega),←table_exact _ _ hf (N-k) (by omega)]

theorem constant_difference (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) :
    ∃ d : ℝ, prodP S.points-prodP T.points = C d := by
  refine ⟨_,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
    (natDegree_le_iff_coeff_eq_zero.mpr ?_))⟩
  intro k hk
  rw [coeff_sub,equal_coeff hs ht hm hk,sub_self]

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.multiply
#print axioms Kasumi.Buried.Extremal.left_shift
#print axioms Kasumi.Buried.Extremal.reverse_coeff
#print axioms Kasumi.Buried.Extremal.equal_coeff
#print axioms Kasumi.Buried.Extremal.constant_difference
