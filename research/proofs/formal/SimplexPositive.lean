import SimplexGaussian

/-! The normalized three-node rules are strictly positive. The short
proof tests the square of the quadratic vanishing at the other nodes
and uses an exact completion of squares for each density. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def squareFunctional (m : ℕ → ℝ) (s r : ℝ) :=
  m 4 - 2*s*m 3 + (s^2+2*r)*m 2 - 2*s*r*m 1 + r^2*m 0

theorem square_test {k : ℕ} (R : Segment (Fin 3) k 5) (a b : ℝ) :
    (∑ i, R.w i * ((R.t i-a)*(R.t i-b))^2) =
      squareFunctional (fun j => betaMoment k j 0) (a+b) (a*b) := by
  dsimp only [squareFunctional]
  rw [← R.moments 4 (by decide),← R.moments 3 (by decide),← R.moments 2 (by decide),
      ← R.moments 1 (by decide),← R.moments 0 (by decide)]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem square_functional_pos {k : ℕ} (hk : 1 ≤ k) (hmax : k ≤ 3) (s r : ℝ) :
    0 < squareFunctional (fun j => betaMoment k j 0) s r := by
  interval_cases k <;> norm_num [squareFunctional,betaMoment,fact,Nat.factorial]
  · linarith [sq_nonneg (r-s/2+1/3),sq_nonneg (s-1)]
  · linarith [sq_nonneg (r-s/3+1/6),sq_nonneg (s-4/5)]
  · linarith [sq_nonneg (r-s/4+1/10),sq_nonneg (s-2/3)]

theorem gauss_positive {k : ℕ} (hk : 1 ≤ k) (hmax : k ≤ 3) (R : Segment (Fin 3) k 5)
    (i : Fin 3) : 0 < R.w i := by
  have hp (a b : ℝ) : 0 < ∑ j, R.w j * ((R.t j-a)*(R.t j-b))^2 := by
    rw [square_test]
    exact square_functional_pos hk hmax _ _
  fin_cases i
  · have h := hp (R.t 1) (R.t 2)
    simp [Fin.sum_univ_three] at h
    exact pos_of_mul_pos_left h (sq_nonneg _)
  · have h := hp (R.t 0) (R.t 2)
    simp [Fin.sum_univ_three] at h
    exact pos_of_mul_pos_left h (sq_nonneg _)
  · have h := hp (R.t 0) (R.t 1)
    simp [Fin.sum_univ_three] at h
    exact pos_of_mul_pos_left h (sq_nonneg _)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.square_test
#print axioms Kasumi.Simplex.square_functional_pos
#print axioms Kasumi.Simplex.gauss_positive
