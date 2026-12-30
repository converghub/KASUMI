import ImpactArmourBoundCost

/-! A quantitative lower bound for the sum of the shear, volume and
mismatch squares. The stretch interval may extend beyond one and the
shear bound need not be small. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled Finset PhaseAffine CrystalStability

def pullFactor {F : Type*} [Field F] [LinearOrder F] (j M : F) :=
  max (1/j^2) (2 + M^2)
def targetFactor {F : Type*} [Field F] [LinearOrder F] (u M : F) :=
  max (4*u^2) (2 + 4*M^2)
def frameFactor {F : Type*} [Field F] [LinearOrder F] (j u M : F) :=
  pullFactor j M * (1 + targetFactor u M)

theorem pull_factor_pos (j M : ℝ) : 0 < pullFactor j M :=
  lt_of_lt_of_le (by positivity : 0 < 2 + M^2) (le_max_right _ _)

theorem target_factor_pos (u M : ℝ) : 0 < targetFactor u M :=
  lt_of_lt_of_le (by positivity : 0 < 2 + 4*M^2) (le_max_right _ _)

theorem frame_factor_pos (j u M : ℝ) : 0 < frameFactor j u M :=
  mul_pos (pull_factor_pos j M) (add_pos one_pos (target_factor_pos u M))

theorem pull_estimate {j J G M : ℝ} (hj : 0 < j) (hJ : j ≤ J) (hg : |G| ≤ M)
    (a : Vec) : dot a a ≤ pullFactor j M * dot (pulled (tilt J G) a) (pulled (tilt J G) a) := by
  have h₀ : 1 ≤ pullFactor j M * J^2 := (inverse_stretch hj hJ).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have h₁ := pair_square (a 1 + G*a 2) (a 2) (-G)
  have h₂ : 2 + G^2 ≤ pullFactor j M :=
    (add_le_add_left (shear_square hg) 2).trans (le_max_right _ _)
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (add_nonneg (sq_nonneg (a 1 + G*a 2)) (sq_nonneg (a 2)))
  simp [dot,pulled,tilt,Fin.sum_univ_three]
  linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (a 0)),h₁,h₃,
    sq_nonneg (a 1 + G*a 2)]

theorem target_estimate {J u G M : ℝ} (hJ : 0 < J) (hu : J ≤ u) (hg : |G| ≤ M)
    (L H : ℝ) : contract (targetRate J G L H) (targetRate J G L H) ≤
      targetFactor u M * (L^2 + H^2) := by
  have h₁ : 4*J^2 ≤ targetFactor u M :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ.le hu 2) (by norm_num)).trans (le_max_left _ _)
  have h₂ : 2 + 4*G^2 ≤ targetFactor u M :=
    (add_le_add_left (mul_le_mul_of_nonneg_left (shear_square hg) (by norm_num)) 2).trans
      (le_max_right _ _)
  simp [contract,targetRate,Fin.sum_univ_three]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg H)]

theorem metric_square (D T : Mat) (B : ℝ) :
    B*contract D D ≤ B*(1+B)*contract (D-T) (D-T) + (1+B)*contract T T := by
  simp only [contract,Pi.sub_apply,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (B*(D i j - T i j) - T i j)]

theorem frame_estimate {j J u G M : ℝ} (hj : 0 < j) (hJ : j ≤ J) (hu : J ≤ u)
    (hg : |G| ≤ M) (a b : Vec) :
    let E := tangent J G a b
    let H := crossRate (tilt J G) a b 1 2
    let L := jacRate (tilt J G) a b
    2*(dot a a * dot b b) ≤ frameFactor j u M * (contract E E + L^2 + H^2) := by
  intro E H L
  let D := crossRate (tilt J G) a b
  let T := targetRate J G L H
  let B := targetFactor u M
  have hp := target_factor_pos u M
  have ht : contract T T ≤ B*(L^2+H^2) := target_estimate (hj.trans_le hJ) hu hg L H
  have hd : contract D D ≤ (1+B)*(contract E E + L^2 + H^2) := by
    change contract D D ≤ (1+B)*(contract (D-T) (D-T) + L^2 + H^2)
    apply le_of_mul_le_mul_left _ (show 0 < B from hp)
    linarith only [metric_square D T B,mul_le_mul_of_nonneg_left ht (add_pos one_pos hp).le]
  have hb : 0 ≤ dot b b := sum_nonneg fun _ _ => mul_self_nonneg _
  have hf : 2*(dot a a * dot b b) ≤ pullFactor j M * contract D D := by
    unfold D
    rw [cross_square]
    linarith only [mul_le_mul_of_nonneg_right (pull_estimate hj hJ hg a) hb,
      mul_nonneg (pull_factor_pos j M).le (sq_nonneg (dot (pulled (tilt J G) a) b))]
  rw [frameFactor,mul_assoc]
  exact hf.trans (mul_le_mul_of_nonneg_left hd (pull_factor_pos j M).le)

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.pull_factor_pos
#print axioms Kasumi.Impact.Atlas.Rail.Armour.target_factor_pos
#print axioms Kasumi.Impact.Atlas.Rail.Armour.frame_factor_pos
#print axioms Kasumi.Impact.Atlas.Rail.Armour.pull_estimate
#print axioms Kasumi.Impact.Atlas.Rail.Armour.target_estimate
#print axioms Kasumi.Impact.Atlas.Rail.Armour.metric_square
#print axioms Kasumi.Impact.Atlas.Rail.Armour.frame_estimate
