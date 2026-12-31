import ImpactArmourCritical

/-! A square identity isolates three terms controlled by the mismatch.
The mixed axial term cancels the product of the two transverse strains.
No normalization or sign condition on the directions is used. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled PhaseAffine CrystalStability

theorem armour_split (J G : ℝ) (a b : Vec) :
    let E := tangent J G a b
    let H := crossRate (tilt J G) a b 1 2
    let L := jacRate (tilt J G) a b
    let D := a 1 * (b 1 - G*b 2)
    let Z := a 2 * b 2
    let B := E 0 1 - G*E 0 2
    2*J^2*(H^2 + 2*G*(dot a a * b 1 * b 2)) + B^2 +
      J^2*(3*D^2 + (1 + 8*G^2)*Z^2) =
    J^2*(H^2 + (H + 2*G*Z)^2 + (a 0 * (b 1 + G*b 2))^2 +
      (a 1 * (b 1 + G*b 2) - Z)^2) + (a 1 * b 0)^2 + 2*J*L*D := by
  simp only [tangent,Pi.sub_apply,volume_rate,crossRate]
  simp [targetRate,pulled,tilt,dot,Fin.sum_univ_three]
  ring

theorem volume_completion {K J A : ℝ} (hK : 0 < K)
    (hA : 1 ≤ A*J^2) (k L D : ℝ) :
    0 ≤ K*J^2*L^2 + 2*k*J*L*D + k*J^2*(k*A/K)*D^2 := by
  apply nonneg_of_mul_nonneg_right _ hK
  have h := mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg (k*D))
  have he := div_mul_cancel₀ (k*A) hK.ne'
  linarith only [sq_nonneg (K*J*L + k*D),h,
    congrArg (fun x => k*J^2*x*D^2) he]

theorem armour_absorption {k K J A : ℝ} (hk : 0 < k) (hK : 0 < K) (hJ : 0 < J)
    (hA : 1 ≤ A*J^2) (G : ℝ) (a b : Vec) :
    let E := tangent J G a b
    let H := crossRate (tilt J G) a b 1 2
    let L := jacRate (tilt J G) a b
    let D := a 1 * (b 1 - G*b 2)
    let Z := a 2 * b 2
    let B := E 0 1 - G*E 0 2
    k*H^2 + K*L^2 ≤ 2*bare k K J G a b +
      k*(A*B^2 + (3 + k*A/K)*D^2 + (1 + 8*G^2)*Z^2) := by
  intro E H L D Z B
  have he := armour_split J G a b
  have hv := volume_completion hK hA k L D
  have hn := mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg B)
  have hs := mul_nonneg (sq_nonneg J) (add_nonneg (sq_nonneg (H + 2*G*Z))
    (add_nonneg (sq_nonneg (a 0 * (b 1 + G*b 2)))
      (sq_nonneg (a 1 * (b 1 + G*b 2) - Z))))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hJ)
  have he' := congrArg (fun x => k*x) he
  dsimp only [bare,B,E,H,L,D,Z] at he' hv hn hs ⊢
  linarith only [he',hv,mul_nonneg hk.le hn,mul_nonneg hk.le hs,
    mul_nonneg hk.le (sq_nonneg (a 1*b 0))]

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.armour_split
#print axioms Kasumi.Impact.Atlas.Rail.Armour.volume_completion
#print axioms Kasumi.Impact.Atlas.Rail.Armour.armour_absorption
