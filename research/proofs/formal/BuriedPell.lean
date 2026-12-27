import BuriedNeighbors

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial
variable {N : ℕ} {xs ys : List ℝ} {R : Finset ℝ} {l u : ℝ}
variable (h : Tight N l u xs ys R)
include h

theorem factored :
    quadratic l u * derivative (prodP xs) = C (N:ℝ)*radical R := by
  have hm : (quadratic l u).Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have ha := (prod_degree xs).trans h.first
  have hz := deriv_ne h.size ha
  have ht : (quadratic l u * derivative (prodP xs)).natDegree ≤ (radical R).natDegree := by
    rw [natDegree_mul hm.ne_zero hz,quadratic_degree,radical_degree,(distinct h).1]
    have hh := natDegree_derivative_le (prodP xs)
    have hn := h.size
    omega
  have he := leading_scalar (radical_monic R) (identity_roots h) (mul_ne_zero hm.ne_zero hz) ht
  rwa [leadingCoeff_mul,hm.leadingCoeff,one_mul,leading_deriv (prod_monic xs) h.size ha] at he

theorem pell :
    quadratic l u * derivative (prodP xs)^2 = C (N:ℝ)^2 * (prodP xs*prodP ys) := by
  rw [pow_two,←mul_assoc,factored h,mul_assoc,(distinct h).2,pow_two,mul_assoc]

def operator (l u : ℝ) (P : ℝ[X]) :=
  derivative (quadratic l u)*derivative P + 2*quadratic l u*derivative (derivative P)

theorem tangent_equation :
    operator l u (prodP xs) = C (N:ℝ)^2*(prodP xs+prodP ys) := by
  have he := congrArg derivative (pell h)
  rw [derivative_mul,derivative_sq,derivative_mul,derivative_sq,derivative_C,
    derivative_mul,←equal_slopes h,map_ofNat] at he
  apply mul_right_cancel₀ (deriv_ne h.size ((prod_degree xs).trans h.first))
  unfold operator
  linear_combination he

theorem common_ode :
    operator l u (prodP xs+prodP ys) = 2*C (N:ℝ)^2*(prodP xs+prodP ys) := by
  have he := tangent_equation h
  unfold operator at *
  rw [map_add,←equal_slopes h,map_add]
  linear_combination 2*he

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.factored
#print axioms Kasumi.Buried.Extremal.pell
#print axioms Kasumi.Buried.Extremal.tangent_equation
#print axioms Kasumi.Buried.Extremal.common_ode
