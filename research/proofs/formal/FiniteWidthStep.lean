import LobeReadout

/-! One-step differences and changes of scale over the reals. The eventual algorithm works in these same normalized coordinates. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

def jump (p : ℝ[X]) := p.comp (X+1) - p
def zoom (p : ℝ[X]) (r : ℝ) := p.comp (C r * X)

theorem value_jump (p : ℝ[X]) (x : ℝ) :
    (jump p).eval x = p.eval (x+1) - p.eval x := by simp [jump]

theorem value_zoom (p : ℝ[X]) (r x : ℝ) :
    (zoom p r).eval x = p.eval (r*x) := by simp [zoom]

theorem jump_deriv (p : ℝ[X]) : jump (derivative p) = derivative (jump p) := by
  simp [jump,derivative_comp]

theorem jump_add (p q : ℝ[X]) : jump (p+q) = jump p + jump q := by
  rw [jump,jump,jump,add_comp]
  ring

theorem jump_scale (p : ℝ[X]) (r : ℝ) : jump (C r * p) = C r * jump p := by
  simp [jump,mul_comp,mul_sub]

theorem polynomial_sum (h : p.natDegree ≤ n) :
    p = ∑ i ∈ Finset.range (n+1), C (p.coeff i) * X^i := by
  simp only [C_mul_X_pow_eq_monomial]
  exact p.as_sum_range' _ (Nat.lt_succ_of_le h)

theorem zoom_width (h : p.natDegree ≤ n) (r : ℝ) :
    (zoom p r).natDegree ≤ n := by
  rw [zoom,natDegree_comp]
  exact (Nat.mul_le_mul h ((natDegree_C_mul_le ..).trans_eq natDegree_X)).trans_eq (Nat.mul_one _)

theorem zoom_coeff (p : ℝ[X]) (i : ℕ) (r : ℝ) :
    (zoom p r).coeff i = p.coeff i*r^i := by
  let m := max p.natDegree i
  have hi : i ∈ Finset.range (m+1) := mem_range.mpr (Nat.lt_succ_of_le (le_max_right ..))
  unfold zoom
  conv_lhs => rw [polynomial_sum (show p.natDegree≤m from le_max_left ..),Polynomial.sum_comp]
  simp only [finset_sum_coeff,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←map_pow,
    coeff_C_mul,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  intro j _ h
  simp [Ne.symm h]

theorem jump_coeff (h : p.natDegree ≤ n) (j : ℕ) :
    (jump p).coeff j = (∑ i ∈ Finset.range (n+1), p.coeff i * (i.choose j:ℝ)) - p.coeff j := by
  rw [jump,coeff_sub]
  congr 1
  conv_lhs => rw [polynomial_sum h,Polynomial.sum_comp]
  simp only [finset_sum_coeff,mul_comp,C_comp,pow_comp,X_comp,coeff_C_mul,coeff_X_add_one_pow]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.value_jump
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.value_zoom
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.jump_deriv
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.jump_add
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.jump_scale
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.polynomial_sum
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.zoom_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.zoom_coeff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.jump_coeff
