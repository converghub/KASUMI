import ImpactArmourBoundStrain

/-! The larger of two coefficients controls both the diagonal and the
axial off-diagonal blocks. The upper bound on the critical weight uses
only arithmetic and finite minima and maxima. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled PhaseAffine CrystalStability

/-- A bounds the reciprocal of the squared stretch. -/
def strainCost {F : Type*} [Field F] [LinearOrder F] (k K A M : F) :=
  max (A*(1 + M^2)/2) (((3 + k*A/K)*strainFactor A M + (1 + 8*M^2))/4)

def weightCeiling {F : Type*} [Field F] [LinearOrder F] (k K j M : F) :=
  strainCost k K (1/j^2) M / 2

theorem strain_cost_nonneg (k K : ℝ) {A : ℝ} (hA : 0 ≤ A) (M : ℝ) :
    0 ≤ strainCost k K A M :=
  le_trans (by positivity : 0 ≤ A*(1 + M^2)/2) (le_max_left _ _)

theorem weight_ceiling_nonneg (k K j M : ℝ) : 0 ≤ weightCeiling k K j M :=
  div_nonneg (strain_cost_nonneg k K (by positivity) M) zero_le_two

theorem strain_cost_bound {k K J A G M : ℝ} (hk : 0 < k) (hK : 0 < K) (hJ : 0 < J)
    (hA : 1 ≤ A*J^2) (hg : |G| ≤ M) (a b : Vec) :
    let E := tangent J G a b
    A*(E 0 1 - G*E 0 2)^2 + (3 + k*A/K)*(a 1*(b 1 - G*b 2))^2 +
      (1 + 8*G^2)*(a 2*b 2)^2 ≤ strainCost k K A M * contract E E := by
  intro E
  have hn := nonneg_of_mul_nonneg_left (zero_le_one.trans hA) (sq_pos_of_pos hJ)
  have hm : A*(1 + M^2)/2 ≤ strainCost k K A M := le_max_left _ _
  have hd : ((3 + k*A/K)*strainFactor A M + (1 + 8*M^2))/4 ≤ strainCost k K A M :=
    le_max_right _ _
  obtain ⟨hu,hz⟩ := diagonal_strain hJ hA hg a b
  have h₁ := mul_le_mul_of_nonneg_left (mixed_strain hg E) hn
  have h₂ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3 + k*A/K)
  have h₃ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1 + 8*G^2)
  have h₄ := mul_le_mul_of_nonneg_right (shear_square hg) (diagonal_nonneg E)
  have h₅ := mul_le_mul_of_nonneg_right hm (mixed_nonneg E)
  have h₆ := mul_le_mul_of_nonneg_right hd (diagonal_nonneg E)
  apply le_trans _ (mul_le_mul_of_nonneg_left (strain_blocks J G a b)
    (strain_cost_nonneg k K hn M))
  dsimp only [E] at h₁ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem inverse_stretch {j J : ℝ} (hj : 0 < j) (hJ : j ≤ J) :
    1 ≤ (1/j^2)*J^2 := by
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_pos hj),one_mul]
  exact pow_le_pow_left₀ hj.le hJ 2

theorem ceiling_estimate {k K j J G M : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hj : 0 < j) (hJ : j ≤ J) (hg : |G| ≤ M) (a b : Vec) :
    k*(crossRate (tilt J G) a b 1 2)^2 + K*(jacRate (tilt J G) a b)^2 ≤
      2*form (weightCeiling k K j M) k K J G a b := by
  have hA := inverse_stretch hj hJ
  have hs := armour_absorption hk hK (hj.trans_le hJ) hA G a b
  have ht := mul_le_mul_of_nonneg_left
    (strain_cost_bound hk hK (hj.trans_le hJ) hA hg a b) hk.le
  dsimp only [form,weightCeiling,penalty] at hs ht ⊢
  linarith only [hs,ht]

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.strain_cost_nonneg
#print axioms Kasumi.Impact.Atlas.Rail.Armour.weight_ceiling_nonneg
#print axioms Kasumi.Impact.Atlas.Rail.Armour.strain_cost_bound
#print axioms Kasumi.Impact.Atlas.Rail.Armour.inverse_stretch
#print axioms Kasumi.Impact.Atlas.Rail.Armour.ceiling_estimate
