import BuriedProduct

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial

variable {P Q : ℝ[X]} {N : ℕ}

theorem leading_scalar (hm : P.Monic) (hd : P ∣ Q) (hq : Q ≠ 0)
    (h : Q.natDegree ≤ P.natDegree) : Q = C Q.leadingCoeff * P := by
  obtain ⟨K,rfl⟩ := hd
  have hk := right_ne_zero_of_mul hq
  rw [natDegree_mul hm.ne_zero hk] at h
  have h0 : K.natDegree = 0 := by omega
  rw [leadingCoeff_mul,hm.leadingCoeff,one_mul,mul_comm]
  congr 1
  exact (eq_C_of_natDegree_eq_zero h0).trans
    (congrArg C (by rw [←coeff_natDegree,h0]))

theorem leading_deriv (hm : P.Monic) (hN : 0 < N) (h : P.natDegree=N) :
    (derivative P).leadingCoeff = (N:ℝ) := by
  have hh := hm.coeff_natDegree
  have he := natDegree_eq_of_degree_eq_some (degree_derivative_eq P (h.symm ▸ hN))
  rw [←coeff_natDegree,he,coeff_derivative,Nat.sub_add_cancel (h.symm ▸ hN),hh,one_mul,
    h,Nat.cast_sub hN,Nat.cast_one]
  ring

theorem deriv_ne (hN : 0 < N) (h : P.natDegree=N) : derivative P ≠ 0 := by
  intro he
  rw [natDegree_eq_zero_of_derivative_eq_zero he] at h
  exact hN.ne h

theorem co_prime {d : ℝ} (h : P-Q = C d) (hd : d ≠ 0) : IsCoprime P Q := by
  refine ⟨C d⁻¹,-C d⁻¹,?_⟩
  rw [neg_mul,←sub_eq_add_neg,←mul_sub,h,←C_mul,inv_mul_cancel₀ hd,C_1]

theorem slopes {d : ℝ} (h : P-Q = C d) : derivative P = derivative Q := by
  have he := congrArg derivative h
  rwa [derivative_sub,derivative_C,sub_eq_zero] at he

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.leading_scalar
#print axioms Kasumi.Buried.Extremal.leading_deriv
#print axioms Kasumi.Buried.Extremal.deriv_ne
#print axioms Kasumi.Buried.Extremal.co_prime
#print axioms Kasumi.Buried.Extremal.slopes
