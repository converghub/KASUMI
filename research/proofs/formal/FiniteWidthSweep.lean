import FiniteWidthRational

/-! Descending substitution from degree n+1 to 1. The missing constant is fixed by G(0)=0. Evaluating the derivative of this same row gives the exact threshold test. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic PressureScan

def sweep (m : ℕ) (S a : ℕ → ℚ) : ℕ → Held (ℕ → ℚ)
  | 0 => ⟨fun _ => 0,0⟩
  | k+1 =>
    let w := sweep m S a k
    let i := m-(k+1)
    let z := row m S a w.get i
    storeRow m (fun j => if j=i+1 then z else w.get j)

theorem swept (hw : p.natDegree≤m) (S : ℕ → ℚ) (hs : ∀ i, (S i:ℝ)=(jump p).coeff i)
    (hk : k≤m) (j : ℕ) (hj : m-k<j) :
    ((sweep m S (factorials m).get k).get j:ℝ)=p.coeff j := by
  induction k generalizing j with
  | zero =>
    simpa [sweep] using (coeff_eq_zero_of_natDegree_lt (hw.trans_lt hj)).symm
  | succ k ih =>
    rw [sweep,stored]
    split
    · split
      · rename_i h
        rw [h]
        exact row_exact hw (by omega) _ _ (hs _) (fun j hj => ih (by omega) j (by omega))
      exact ih (by omega) j (by omega)
    rw [Rat.cast_zero]
    exact (coeff_eq_zero_of_natDegree_lt (hw.trans_lt (by omega))).symm

def coeffs (n : ℕ) (r : ℚ) :=
  let a := (factorials (n+1)).get
  let S := (rhs n r).get
  let w := sweep (n+1) S a (n+1)
  storeRow (n+1) (fun j => if j=0 then 0 else w.get j)

theorem coeffs_exact (n : ℕ) (r : ℚ) (i : ℕ) :
    ((coeffs n r).get i:ℝ)=(potential n (r:ℝ)).coeff i := by
  rw [coeffs,stored]
  split
  · split
    · rename_i h;rw [h,coeff_zero_eq_eval_zero,anchored,Rat.cast_zero]
    exact swept (potential_width n (r:ℝ)) _ (by intro i;rw [equation,rhs_exact])
      le_rfl _ (by omega)
  rw [Rat.cast_zero]
  exact (coeff_eq_zero_of_natDegree_lt ((potential_width n _).trans_lt (by omega))).symm

def chi (n : ℕ) (r : ℚ) :=
  let A := (coeffs n r).get
  ∑ j∈Finset.range (n+1), A (j+1)*(j+1:ℚ)

theorem chi_exact (n : ℕ) (r : ℚ) : (chi n r:ℝ)=(threshold n).eval (r:ℝ) := by
  rw [←endpoint,eval_eq_sum_range' (Nat.lt_succ_of_le (field_width n (r:ℝ)))]
  simp only [chi,Rat.cast_sum,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,
    coeffs_exact,field,coeff_derivative,one_pow,mul_one]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.swept
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.coeffs_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.chi_exact
