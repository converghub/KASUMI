import BuriedLeading

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial
variable {N : ℕ} {xs ys : List ℝ} {R : Finset ℝ} {l u : ℝ}

structure Tight (N : ℕ) (l u : ℝ) (xs ys : List ℝ) (R : Finset ℝ) : Prop where
  size : 0 < N
  first : xs.length = N
  second : ys.length = N
  apart : ∃ d : ℝ, prodP xs - prodP ys = C d ∧ d ≠ 0
  over : ∀ p ∈ xs, loc p ∈ R
  under : ∀ p ∈ ys, loc p ∈ R
  left : l ∈ R
  right : u ∈ R
  wide : l < u
  containsAll : ∀ v ∈ R, v ∈ Icc l u
  small : R.card ≤ N+1

variable (h : Tight N l u xs ys R)
include h

theorem equal_slopes : derivative (prodP xs) = derivative (prodP ys) := by
  obtain ⟨_,he,_⟩ := h.apart
  exact slopes he

theorem divided : prodP xs * prodP ys ∣ radical R * derivative (prodP xs) := by
  obtain ⟨_,he,hd⟩ := h.apart
  refine (co_prime he hd).mul_dvd (common_factor xs R h.over) ?_
  rw [equal_slopes h]
  exact common_factor ys R h.under

theorem distinct :
    R.card = N+1 ∧ radical R * derivative (prodP xs) = C (N:ℝ) * (prodP xs*prodP ys) := by
  let A := prodP xs
  let B := prodP ys
  have ha : A.natDegree = N := (prod_degree _).trans h.first
  have hb : B.natDegree = N := (prod_degree _).trans h.second
  have h1 := h.size
  have h2 := h.small
  have hz : derivative A ≠ 0 := deriv_ne h1 ha
  have hv := mul_ne_zero (radical_monic R).ne_zero hz
  have hd := natDegree_le_of_dvd (divided h) hv
  have hw : (A*B).natDegree = N+N := by
    rw [natDegree_mul (prod_monic _).ne_zero (prod_monic _).ne_zero,ha,hb]
  have ht : (derivative A).natDegree = N-1 :=
    (natDegree_eq_of_degree_eq_some (degree_derivative_eq A (ha.symm ▸ h.size))).trans
      (congrArg (·-1) ha)
  have he : (radical R*derivative A).natDegree = R.card+(N-1) := by
    rw [natDegree_mul (radical_monic R).ne_zero hz,radical_degree,ht]
  change (A*B).natDegree ≤ (radical R*derivative A).natDegree at hd
  rw [hw,he] at hd
  refine ⟨by omega,?_⟩
  have hh := leading_scalar ((prod_monic xs).mul (prod_monic ys)) (divided h) hv
    (he.le.trans ((show R.card+(N-1) ≤ N+N by omega).trans hw.ge))
  rw [leadingCoeff_mul,(radical_monic R).leadingCoeff,one_mul,leading_deriv (prod_monic xs)
    h.size ha] at hh
  exact hh

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.equal_slopes
#print axioms Kasumi.Buried.Extremal.divided
#print axioms Kasumi.Buried.Extremal.distinct
