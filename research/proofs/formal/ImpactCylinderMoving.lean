import ImpactCylinderBoost

/-! A cylinder translating at constant velocity. The graph coordinates
are time, axial position and the second transverse coordinate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled PhaseAffine Surface

def moving (R : ℝ) (hR : 0 < R) (c : Vec) : Sheet := advect (sheet R hR) c

variable (R : ℝ) (hR : 0 < R) (c y : Vec)

theorem moving_height :
    (moving R hR c).h y = c 1 * y 0 + height R (y 2 - c 2 * y 0) := rfl

theorem moving_graph : graph (moving R hR c) = Boost.graph c (graph (sheet R hR)) :=
  advect_graph _ _

theorem moving_face :
    Boost.pull c (face (graph (moving R hR c)) y) =
      face (graph (sheet R hR)) (Boost.chart c 2 y) :=
  advect_face _ _ _

theorem moving_jacobian :
    jacobian (moving R hR c) y = jacobian (sheet R hR) (Boost.chart c 2 y) :=
  advect_jacobian _ _ _

theorem moving_normal :
    unitNormal (moving R hR c) y = unitNormal (sheet R hR) (Boost.chart c 2 y) :=
  advect_normal _ _ _

theorem moving_velocity :
    velocity (moving R hR c) y = dot (unitNormal (sheet R hR) (Boost.chart c 2 y)) c := by
  rw [moving,advect_velocity,stationary,zero_add]
  rfl

theorem moving_curvature :
    curvature (moving R hR c) y = curvature (sheet R hR) (Boost.chart c 2 y) :=
  advect_curvature _ _ _

theorem moving_curvature_eq (hy : |y 2 - c 2 * y 0| < R/2) :
    curvature (moving R hR c) y = -(1/R) := by
  rw [moving_curvature]
  exact curvature_eq R hR _ hy

theorem moving_force (σ : ℝ) :
    force (isotropic (moving R hR c) σ) y =
      force (isotropic (sheet R hR) σ) (Boost.chart c 2 y) :=
  advect_force _ _ _ _

theorem moving_power (σ : ℝ) :
    Surface.power (isotropic (moving R hR c) σ) y =
      dot (force (isotropic (sheet R hR) σ) (Boost.chart c 2 y)) c := by
  rw [moving,advect_power,power_zero,zero_add]
  rfl

theorem moving_time :
    d 0 (moving R hR c).h y = c 1 - d 2 (sheet R hR).h (Boost.chart c 2 y) * c 2 := by
  let z := Boost.chart c 2 y
  have e₀ : conormal (sheet R hR) z 0 = 0 := by
    change conormal (sheet R hR) z ((sheet R hR).k.succAbove 0) = 0
    rw [conormal,ins_other,flat R hR z _ (by decide),neg_zero]
  have e₁ : conormal (sheet R hR) z 1 = 1 := ins_self _ _ _
  have e₂ : conormal (sheet R hR) z 2 = -d 2 (sheet R hR).h z := ins_other _ _ _ 1
  rw [moving,advect_time,flat R hR _ 0 (by decide),zero_add]
  change dot (conormal (sheet R hR) z) c = _
  rw [dot,Fin.sum_univ_three,e₀,e₁,e₂,zero_mul,zero_add,one_mul,neg_mul,sub_eq_add_neg]

theorem moving_power_eq (σ : ℝ) (hy : |y 2 - c 2 * y 0| < R/2) :
    Surface.power (isotropic (moving R hR c) σ) y =
      σ/R * (c 1 - (y 2 - c 2 * y 0) / Real.sqrt (R^2 - (y 2 - c 2 * y 0)^2) * c 2) := by
  rw [Surface.power,curvature_force,moving_curvature_eq R hR c y hy,moving_time,
    slope R hR (Boost.chart c 2 y) hy]
  rw [show Boost.chart c 2 y 2 = y 2 - c 2 * y 0 by rfl]
  ring

theorem transverse_power (σ : ℝ) (hc : c 2 = 0) (hy : |y 2| < R/2) :
    Surface.power (isotropic (moving R hR c) σ) y = σ/R * c 1 := by
  rw [moving_power_eq R hR c y σ (by simpa only [hc,zero_mul,sub_zero] using hy),
    hc,mul_zero,sub_zero]

theorem transverse_power_ne (σ : ℝ) (hσ : σ ≠ 0) (hc : c 2 = 0) (hv : c 1 ≠ 0)
    (hy : |y 2| < R/2) : Surface.power (isotropic (moving R hR c) σ) y ≠ 0 := by
  rw [transverse_power R hR c y σ hc hy]
  exact mul_ne_zero (div_ne_zero hσ hR.ne') hv

theorem lateral_power_ne (σ : ℝ) (hσ : σ ≠ 0) (hc : c 1 = 0) (hv : c 2 ≠ 0)
    (hy : |y 2 - c 2 * y 0| < R/2) (hz : y 2 - c 2 * y 0 ≠ 0) :
    Surface.power (isotropic (moving R hR c) σ) y ≠ 0 := by
  rw [moving_power_eq R hR c y σ hy,hc,zero_sub]
  exact mul_ne_zero (div_ne_zero hσ hR.ne')
    (neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hz
      (Real.sqrt_pos.mpr (core_pos R hR _ hy)).ne') hv))

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_height
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_graph
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_face
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_jacobian
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_normal
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_velocity
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_curvature
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_curvature_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_force
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_power
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_time
#print axioms Kasumi.Impact.Atlas.Cylinder.moving_power_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.transverse_power
#print axioms Kasumi.Impact.Atlas.Cylinder.transverse_power_ne
#print axioms Kasumi.Impact.Atlas.Cylinder.lateral_power_ne
