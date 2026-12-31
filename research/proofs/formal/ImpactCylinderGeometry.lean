import ImpactCylinderHeight

/-! The co-normal points towards the cylinder axis. Its normalized vertical
slope is affine on the exact arc, giving the signed curvature by differentiation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled PhaseAffine Surface Filter
open scoped Topology

variable (R : ℝ) (hR : 0 < R) (y : Vec)

theorem jacobian_eq (hy : |y 2| < R/2) :
    jacobian (sheet R hR) y = R / Real.sqrt (R^2 - (y 2)^2) := by
  have hp := core_pos R hR (y 2) hy
  have hs := Real.sqrt_pos.mpr hp
  apply (sq_eq_sq₀ (jacobian_pos _ _).le (div_pos hR hs).le).mp
  rw [jacobian_sq,m2,flat R hR y 1 (by decide),slope R hR y hy,
    div_pow,div_pow,Real.sq_sqrt hp.le]
  have hn := hp.ne'
  field_simp

theorem ratio_eq (hy : |y 2| < R/2) :
    slopeRatio (sheet R hR) 2 y = y 2 / R := by
  rw [slopeRatio,if_neg (by decide : (2:Axis) ≠ 0),slope R hR y hy,jacobian_eq R hR y hy]
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (core_pos R hR (y 2) hy)).ne' _ _

theorem normal_one : unitNormal (sheet R hR) y 1 = 1 / jacobian (sheet R hR) y := by
  change unitNormal (sheet R hR) y (sheet R hR).k = _
  rw [unitNormal,conormal,ins_self]

theorem normal_two (hy : |y 2| < R/2) : unitNormal (sheet R hR) y 2 = -(y 2 / R) := by
  change unitNormal (sheet R hR) y ((sheet R hR).k.succAbove 1) = _
  rw [unitNormal,conormal,ins_other,neg_div,←ratio_eq R hR y hy,
    slopeRatio,if_neg (by decide : (2:Axis) ≠ 0)]
  rfl

theorem normal_eq (hy : |y 2| < R/2) :
    unitNormal (sheet R hR) y = ![0, Real.sqrt (R^2 - (y 2)^2) / R, -(y 2 / R)] := by
  funext i
  fin_cases i
  · exact tangent R hR y
  · change unitNormal (sheet R hR) y 1 = Real.sqrt (R^2 - (y 2)^2) / R
    rw [normal_one,jacobian_eq R hR y hy,one_div,inv_div]
  exact normal_two R hR y hy

theorem ratio_deriv (hy : |y 2| < R/2) :
    d 2 (slopeRatio (sheet R hR) 2) y = 1/R := by
  apply (differentiate (slopeRatio_smooth (sheet R hR) 2) 2 y).unique
  apply (((hasDerivAt_id' (0:ℝ)).const_add (y 2)).div_const R).congr_of_eventuallyEq
  have h : ∀ᶠ t : ℝ in 𝓝 0, |y 2 + t| < R/2 :=
    (isOpen_lt (continuous_const.add continuous_id').abs continuous_const).eventually_mem
      (by simpa using hy)
  filter_upwards [h] with t ht
  have he : perturbed 2 y t 2 = y 2 + t := by simp [perturbed,Surface.step]
  exact (ratio_eq R hR _ (by rwa [he])).trans (congrArg (· / R) he)

theorem curvature_eq (hy : |y 2| < R/2) :
    curvature (sheet R hR) y = -(1/R) := by
  have e (i : Axis) (hi : i ≠ 2) : slopeRatio (sheet R hR) i = fun _ => 0 := by
    funext z
    simp [slopeRatio,flat R hR z i hi]
  rw [curvature,Surface.div,Fin.sum_univ_three,e 0 (by decide),e 1 (by decide),
    ratio_deriv R hR y hy]
  simp [d]

theorem force_eq (σ : ℝ) (hy : |y 2| < R/2) :
    force (isotropic (sheet R hR) σ) y = (σ/R) • conormal (sheet R hR) y := by
  funext i
  rw [force,curvature_force,curvature_eq R hR y hy,Pi.smul_apply,smul_eq_mul]
  ring

theorem power_zero (σ : ℝ) : Surface.power (isotropic (sheet R hR) σ) y = 0 := by
  rw [Surface.power,flat R hR y 0 (by decide),mul_zero]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.jacobian_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.ratio_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.normal_one
#print axioms Kasumi.Impact.Atlas.Cylinder.normal_two
#print axioms Kasumi.Impact.Atlas.Cylinder.normal_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.ratio_deriv
#print axioms Kasumi.Impact.Atlas.Cylinder.curvature_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.force_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.power_zero
