import ImpactCylinderRimCompact

/-! Piecewise degree-six polynomials for the clamped profiles.
The moment computation integrates each monomial by the fundamental theorem. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def bottomCoeffs : Fin 5 → Fin 7 → ℝ :=
  ![0,![1,0,0,0,0,0,0],0,![1,0,-3,2,0,0,0],![0,0,12,-8,-36,48,-16]]

def topCoeffs : Fin 5 → Fin 7 → ℝ :=
  ![0,![1,0,0,0,0,0,0],![5,-12,9,-2,0,0,0],
    ![-80,432,-900,936,-516,144,-16],![5,-12,9,-2,0,0,0]]

theorem bottom_piece (j : Fin 5) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    masks j y = ∑ i : Fin 7, bottomCoeffs j i * y^i.val := by
  rw [congrFun (masks_lower y hy.2) j,rise_core hy]
  fin_cases j <;> simp [Fin.sum_univ_succ,bulge,cubic,bottomCoeffs] <;> ring

theorem top_piece (j : Fin 5) (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) :
    masks j y = ∑ i : Fin 7, topCoeffs j i * y^i.val := by
  have h : y-1 ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩
  rw [congrFun (masks_upper y hy.1) j,rise_core h]
  fin_cases j <;> simp [Fin.sum_univ_succ,bulge,cubic,topCoeffs] <;> ring

def pieceSum (d : Fin 7 → ℝ) (u w : ℝ) (n : ℕ) :=
  ∑ i : Fin 7, d i * ((w^(i.val+n+1)-u^(i.val+n+1))/(i.val+n+1 : ℝ))

theorem mask_integral {p : ℝ} (hp : 0 < p) (j : Fin 5) (n : ℕ) (u w : ℝ) (h : u ≤ w)
    (d : Fin 7 → ℝ) (hd : ∀ y ∈ Icc u w, masks j y = ∑ i : Fin 7, d i*y^i.val) :
    (∫ y in u..w, (compactLens p hp j).span y * y^n) =
      (w^(n+1)-u^(n+1))/(n+1 : ℝ) + p * pieceSum d u w n := by
  let F (i : Fin 7) (y : ℝ) := d i * y^(i.val+n)
  have hF (i : Fin 7) : Continuous (F i) := continuous_const.mul (continuous_id.pow _)
  have hG : Continuous (fun y => p * ∑ i, F i y) :=
    continuous_const.mul (continuous_finset_sum _ fun i _ => hF i)
  have e : (∫ y in u..w, (compactLens p hp j).span y * y^n) =
      ∫ y in u..w, y^n + p * ∑ i, F i y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le h] at hy
    simp only [compactLens,hd y hy,F,pow_add,add_mul,one_mul,mul_assoc,Finset.sum_mul]
  have hP : Continuous fun y : ℝ => y^n := continuous_id.pow _
  rw [e,intervalIntegral.integral_add (hP.intervalIntegrable _ _)
      (hG.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum (f := F) (fun i _ => (hF i).intervalIntegrable _ _)]
  simp only [F,intervalIntegral.integral_const_mul,polynomial_integral,pieceSum,Nat.cast_add]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.bottom_piece
#print axioms Kasumi.Impact.Atlas.Cylinder.top_piece
#print axioms Kasumi.Impact.Atlas.Cylinder.mask_integral
