import ImpactArmourBoundSquare

/-! Two estimates of the transverse strain follow from the diagonal
of the mismatch. Their minimum stays bounded as shear grows at fixed
positive stretch. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled PhaseAffine CrystalStability

def diagonalSq (E : Mat) := (E 0 0)^2 + (E 1 1)^2 + (E 2 2)^2
def mixedSq (E : Mat) := (E 0 1)^2 + (E 0 2)^2
def strainFactor {F : Type*} [Field F] [LinearOrder F] (A M : F) :=
  min (1 + (M^2)^2) (1 + A^2)

theorem diagonal_nonneg (E : Mat) : 0 ≤ diagonalSq E := by
  unfold diagonalSq
  positivity

theorem mixed_nonneg (E : Mat) : 0 ≤ mixedSq E := by
  unfold mixedSq
  positivity

theorem strain_blocks (J G : ℝ) (a b : Vec) :
    let E := tangent J G a b
    diagonalSq E + 2*mixedSq E ≤ contract E E := by
  intro E
  have h₁ : E 1 0 = E 0 1 := by
    simp only [E,tangent,Pi.sub_apply,crossRate]
    simp [targetRate,add_comm]
  have h₂ : E 2 0 = E 0 2 := by
    simp only [E,tangent,Pi.sub_apply,crossRate]
    simp [targetRate,add_comm]
  simp only [diagonalSq,mixedSq,contract,Fin.sum_univ_three,h₁,h₂]
  linarith only [sq_nonneg (E 1 2),sq_nonneg (E 2 1)]

theorem pair_square (x y t : ℝ) : (x + t*y)^2 ≤ (1 + t^2)*(x^2+y^2) := by
  linarith only [sq_nonneg (t*x-y)]

theorem shear_square {G M : ℝ} (hg : |G| ≤ M) : G^2 ≤ M^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg G) hg 2

theorem mixed_strain {G M : ℝ} (hg : |G| ≤ M) (E : Mat) :
    (E 0 1 - G*E 0 2)^2 ≤ (1 + M^2)*mixedSq E := by
  have h := mul_le_mul_of_nonneg_right (shear_square hg) (mixed_nonneg E)
  unfold mixedSq at h ⊢
  linarith only [h,pair_square (E 0 1) (E 0 2) (-G)]

theorem diagonal_strain {J G A M : ℝ} (hJ : 0 < J) (hA : 1 ≤ A*J^2) (hg : |G| ≤ M)
    (a b : Vec) :
    let E := tangent J G a b
    4*(a 1 * (b 1 - G*b 2))^2 ≤ strainFactor A M * diagonalSq E ∧
    4*(a 2 * b 2)^2 ≤ diagonalSq E := by
  intro E
  let D := a 1 * (b 1 - G*b 2)
  have h₁ : E 1 1 + G^2*E 2 2 = 2*D := by
    simp only [E,D,tangent,Pi.sub_apply,crossRate]
    simp [targetRate,pulled,tilt,Fin.sum_univ_three]
    ring
  have h₂ : E 0 0 + J^2*E 2 2 = -(2*J^2*D) := by
    simp only [E,D,tangent,Pi.sub_apply,crossRate,volume_rate]
    simp [targetRate,pulled,tilt,Fin.sum_univ_three]
    ring
  have hz : E 2 2 = 2*(a 2 * b 2) := by
    simp only [E,tangent,Pi.sub_apply,crossRate]
    simp [targetRate,pulled,tilt,Fin.sum_univ_three]
    ring
  have h₀ := diagonal_nonneg E
  constructor
  · rw [strainFactor, min_mul_of_nonneg _ _ h₀,le_min_iff]
    constructor
    · have ht : (E 1 1)^2 + (E 2 2)^2 ≤ diagonalSq E := by
        unfold diagonalSq
        linarith only [sq_nonneg (E 0 0)]
      calc
        4*D^2 = (E 1 1 + G^2*E 2 2)^2 := by rw [h₁]; ring
        _ ≤ _ := pair_square _ _ _
        _ ≤ _ := mul_le_mul (add_le_add_left (pow_le_pow_left₀ (sq_nonneg G)
          (shear_square hg) 2) 1) ht (by positivity) (by positivity)
    have ht : (E 0 0)^2 + (E 2 2)^2 ≤ diagonalSq E := by
      unfold diagonalSq
      linarith only [sq_nonneg (E 1 1)]
    have hs : 1+(J^2)^2 ≤ (J^2)^2*(1+A^2) := by
      linarith only [one_le_pow₀ hA (n:=2)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sq_pos_of_pos hJ))
    calc
      (J^2)^2*(4*D^2) = (E 0 0 + J^2*E 2 2)^2 := by rw [h₂]; ring
      _ ≤ _ := pair_square _ _ _
      _ ≤ (J^2)^2*(1+A^2)*diagonalSq E := mul_le_mul hs ht (by positivity) (by positivity)
      _ = _ := mul_assoc _ _ _
  unfold diagonalSq
  rw [hz]
  linarith only [sq_nonneg (E 0 0),sq_nonneg (E 1 1)]

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.diagonal_nonneg
#print axioms Kasumi.Impact.Atlas.Rail.Armour.mixed_nonneg
#print axioms Kasumi.Impact.Atlas.Rail.Armour.strain_blocks
#print axioms Kasumi.Impact.Atlas.Rail.Armour.pair_square
#print axioms Kasumi.Impact.Atlas.Rail.Armour.shear_square
#print axioms Kasumi.Impact.Atlas.Rail.Armour.mixed_strain
#print axioms Kasumi.Impact.Atlas.Rail.Armour.diagonal_strain
