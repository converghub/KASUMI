import BuriedPell

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial

def stretch (P : ℝ[X]) := X*derivative P

theorem stretch_coeff (P : ℝ[X]) (k : ℕ) :
    (stretch P).coeff k = (k:ℝ)*P.coeff k := by
  cases k with
  | zero => simp [stretch]
  | succ k =>
    rw [stretch,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem diagonal (l u : ℝ) (P : ℝ[X]) :
    operator l u P = stretch (stretch P)+stretch (stretch P) -
      C (l+u)*(derivative P+stretch (derivative P)+stretch (derivative P)) +
      C (2*l*u)*derivative (derivative P) := by
  simp only [operator,quadratic,stretch,derivative_mul,derivative_X_sub_C,derivative_X,
    map_add,map_mul,map_ofNat]
  ring

theorem diag_coeff (l u : ℝ) (P : ℝ[X]) (k : ℕ) (hk : P.natDegree ≤ k) :
    (operator l u P).coeff k = 2*(k:ℝ)^2*P.coeff k := by
  have h1 := coeff_eq_zero_of_natDegree_lt (show P.natDegree < k+1 by omega)
  have h2 := coeff_eq_zero_of_natDegree_lt (show P.natDegree < k+1+1 by omega)
  rw [diagonal]
  simp only [coeff_add,coeff_sub,coeff_C_mul,stretch_coeff,coeff_derivative,h1,h2]
  ring

theorem nonresonant (l u : ℝ) (P : ℝ[X]) (N : ℕ)
    (he : operator l u P = 2*C (N:ℝ)^2*P) (hm : ∀ j ≥ N, P.coeff j = 0) : P = 0 := by
  by_contra hp
  have hl := leadingCoeff_ne_zero.mpr hp
  have hx : P.coeff P.natDegree ≠ 0 := by rwa [coeff_natDegree]
  have hd : P.natDegree < N := lt_of_not_ge fun h => hx (hm _ h)
  have h := congrArg (fun Q : ℝ[X] => Q.coeff P.natDegree) he
  change (operator l u P).coeff _ = (2*C (N:ℝ)^2*P).coeff _ at h
  rw [diag_coeff l u P _ le_rfl,←map_pow,
    show 2*C ((N:ℝ)^2) = C (2*(N:ℝ)^2) by rw [map_mul,map_ofNat],coeff_C_mul] at h
  have hz := mul_right_cancel₀ hx h
  have hk := pow_lt_pow_left₀ (show (P.natDegree:ℝ) < N by exact_mod_cast hd)
    (by positivity) (by decide : 2 ≠ 0)
  linarith only [hk,hz]

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.stretch_coeff
#print axioms Kasumi.Buried.Extremal.diagonal
#print axioms Kasumi.Buried.Extremal.diag_coeff
#print axioms Kasumi.Buried.Extremal.nonresonant
