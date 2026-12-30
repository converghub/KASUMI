import ImpactOpticsBroad

/-! A common row budget is closed under convex mixtures, including the combination needed for the time contribution. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}


def blend (w : ℝ) (M N : Matrix5 ℝ) : Matrix5 ℝ := fun i j =>
  (1-w)*M i j+w*N i j

theorem row_blend {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    (hx : rowSize x ≤ R) (hy : rowSize y ≤ R) :
    rowSize (fun j => (1-w)*x j+w*y j) ≤ R := by
  have ht := sub_nonneg.mpr hw.2
  apply le_trans (b:=(1-w)*rowSize x+w*rowSize y)
  · rw [rowSize,rowSize,rowSize,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => (abs_add_le _ _).trans ?_)
    rw [abs_mul,abs_mul,abs_of_nonneg hw.1,abs_of_nonneg ht]
  linarith only [mul_le_mul_of_nonneg_left hx ht,mul_le_mul_of_nonneg_left hy hw.1]

theorem convex {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) {M N : Matrix5 ℝ}
    (hu : safeRows M R) (hv : safeRows N R) : safeRows (blend w M N) R := by
  have he : combination (blend w M N) = fun j =>
      (1-w)*combination M j+w*combination N j := by
    funext j
    simp only [combination,blend]
    ring
  refine ⟨fun i => row_blend hw (hu.1 i) (hv.1 i),?_⟩
  rw [he]
  exact row_blend hw hu.2 hv.2

theorem divide_rows (hp : 0 < p) {M N : Matrix5 ℝ} (hu : safeRows M R)
    (he : ∀ i j, M i j = p*N i j) : safeRows N (R/p) := by
  have step {x y : Heat} (hx : rowSize x ≤ R) (h : ∀ j, x j = p*y j) : rowSize y ≤ R/p := by
    rw [le_div_iff₀ hp,mul_comm,rowSize,Finset.mul_sum]
    simpa only [rowSize,h,abs_mul,abs_of_pos hp] using hx
  refine ⟨fun i => step (hu.1 i) (he i),step hu.2 ?_⟩
  intro j
  simp only [combination,he]
  ring

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.row_blend
#print axioms Kasumi.Impact.Port.Optics.convex
#print axioms Kasumi.Impact.Port.Optics.divide_rows
