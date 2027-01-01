import material_common

/-! The three-dimensional determinant estimate is proved directly from
row products. No a priori bound on the singular values is used. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic

def rowPair (x y : Vec) : ℝ := ∑ i, x i * y i

def rowNormal (x y : Vec) : Vec :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem row_positive (x : Vec) : 0 ≤ rowPair x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem matrix_positive (F : Mat) : 0 ≤ contract F F :=
  Finset.sum_nonneg fun i _ => row_positive (F i)

theorem row_identity (x y : Vec) :
    rowPair (rowNormal x y) (rowNormal x y) + rowPair x y ^ 2 = rowPair x x * rowPair y y := by
  simp [rowNormal,rowPair,Fin.sum_univ_three]
  ring

theorem determinant_bound (F : Mat) :
    jac F ^ 2 ≤ rowPair (F 0) (F 0) * (rowPair (F 1) (F 1) * rowPair (F 2) (F 2)) := by
  have he : jac F = rowPair (F 0) (rowNormal (F 1) (F 2)) := by
    simp [jac,Matrix.det_fin_three,rowNormal,rowPair,Fin.sum_univ_three]
    ring
  rw [he]
  let n := rowNormal (F 1) (F 2)
  calc
    _ ≤ rowPair (F 0) (F 0) * rowPair n n := by
      rw [← row_identity]
      exact le_add_of_nonneg_left (row_positive _)
    _ ≤ _ := by
      rw [← row_identity (F 1) (F 2)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (row_positive _)

theorem triple_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * (b * c)) ≤ (a+b+c)^3 := by
  have he : (a+b+c)^3 - 27 * (a * (b * c)) =
      (c - (a+b)/2)^2 * (c + 4*(a+b)) + 27/4 * c * (a-b)^2 := by ring
  rw [← sub_nonneg,he]
  positivity

theorem excess_nonneg {F : Mat} {j : ℝ} (hJ : j^3 = jac F) : 0 ≤ excess F j := by
  have hh : (3*j^2)^3 ≤ (contract F F)^3 := by
    rw [show (3*j^2)^3 = 27*(j^3)^2 by ring,hJ]
    have he : contract F F = rowPair (F 0) (F 0) + rowPair (F 1) (F 1) +
        rowPair (F 2) (F 2) := Fin.sum_univ_three _
    rw [he]
    exact (mul_le_mul_of_nonneg_left (determinant_bound F) (by norm_num)).trans
      (triple_bound (row_positive _) (row_positive _) (row_positive _))
  apply sub_nonneg.mpr
  by_contra! hn
  exact (not_lt.mpr hh) (pow_lt_pow_left₀ hn (matrix_positive F) (by decide))

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.row_positive
#print axioms Kasumi.FreeBoundary.Material.matrix_positive
#print axioms Kasumi.FreeBoundary.Material.row_identity
#print axioms Kasumi.FreeBoundary.Material.determinant_bound
#print axioms Kasumi.FreeBoundary.Material.triple_bound
#print axioms Kasumi.FreeBoundary.Material.excess_nonneg
