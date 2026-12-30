import ImpactStiffNoise
import ImpactResolution

/-! Use the continuous heat extension at the two limits, including when
neither endpoint is a physical gas. The nonlinear heat modulus saturates
at the full prior heat span. A linear bound is available as well. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b : Fluid} {L : Load} {x y w : ℝ} (ha : Fits o a)

def stiffThermal (o : Shot) := o.factor * Shape.U o.G o.r
def stiffHeat (o : Shot) (L : Load) (y : ℝ) := o.closed (stiffGamma o L y)

theorem stiff_thermal_pos (o : Shot) : 0 < stiffThermal o :=
  mul_pos o.factor_pos ((Shape.L_pos o.r_gt).trans (Shape.L_lt_U o.r_gt o.G_gt))

theorem stiff_breadth (o : Shot) (hw : 0 ≤ w) : o.breadth w ≤ stiffThermal o*w := by
  apply (o.exact_resolution hw).mp
  intro x hx y hy h
  rw [Shot.loss,Shot.loss,←mul_sub,abs_mul,abs_of_pos o.factor_pos]
  have hu := (Shape.forward_optimal o.r_gt o.G_gt o.open_allowed o.closed_bound).1 x hx y hy
  refine (mul_le_mul_of_nonneg_left hu o.factor_pos.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left h (stiff_thermal_pos o).le

theorem stiff_closed (hx : x ∈ Icc 1 o.G) (hy : y ∈ Icc 1 o.G) (h : |y-x| ≤ w) :
    |o.closed y-o.closed x| ≤ o.breadth w := by
  rcases le_total x y with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr (o.increasing.monotoneOn hx.1 hy.1 he))]
    exact o.closed_diameter hx hy he (abs_le.mp h).2
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (o.increasing.monotoneOn hy.1 hx.1 he))]
  rw [abs_sub_comm] at h
  exact o.closed_diameter hy hx he (abs_le.mp h).2

include ha in
theorem stiff_heat_breadth (hz : o.Z < L.Z o.d) (hy : |y-(incident o a).star L| ≤ w) :
    |stiffHeat o L y-a.heat o.d| ≤ o.breadth (stiffFactor o L*w) := by
  rw [ha.heat,←o.closed_eq a.g.exponent]
  exact stiff_closed ⟨a.g.exponent.le,ha.allowed.2.1⟩ (stiff_gamma_mem o L y)
    ((stiff_gamma_noise ha hz y).trans (mul_le_mul_of_nonneg_left hy (stiff_factor_pos hz).le))

include ha in
theorem stiff_heat_noise (hz : o.Z < L.Z o.d) (y : ℝ) :
    |stiffHeat o L y-a.heat o.d| ≤ stiffThermal o*stiffFactor o L*|y-(incident o a).star L| := by
  rw [mul_assoc]
  exact (stiff_heat_breadth ha hz (le_refl _)).trans
    (stiff_breadth o (mul_nonneg (stiff_factor_pos hz).le (abs_nonneg _)))

include ha in
theorem stiff_heat_exact (hz : o.Z < L.Z o.d) :
    stiffHeat o L ((incident o a).star L) = a.heat o.d := by
  rw [stiffHeat,stiff_gamma_exact ha hz,o.closed_eq a.g.exponent,ha.heat]

include ha in
theorem stiff_heat_inverse (hb : Fits o b) (hz : o.Z < L.Z o.d) :
    |b.heat o.d-a.heat o.d| ≤
      stiffThermal o*stiffFactor o L * |(incident o b).star L-(incident o a).star L| := by
  rw [←stiff_heat_exact hb hz]
  exact stiff_heat_noise ha hz _

include ha in
theorem stiff_heat_forward (hb : Fits o b) (hz : o.Z < L.Z o.d) :
    o.factor*Shape.L o.r * |(incident o b).star L-(incident o a).star L| ≤
      stiffForward o * stiffMargin o L * |b.heat o.d-a.heat o.d| := by
  have hh : o.factor*Shape.L o.r*|b.g.γ-a.g.γ| ≤ |b.heat o.d-a.heat o.d| := by
    have hg := (Shape.inverse_optimal o.r_gt o.G_gt o.open_allowed
      (fun _ h => h.1)).1 a.g.γ ha.allowed b.g.γ hb.allowed
    rw [ha.heat,hb.heat,Shot.loss,Shot.loss,←mul_sub,abs_mul,abs_of_pos o.factor_pos,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ (Shape.L_pos o.r_gt)).mp hg) o.factor_pos.le
  refine (mul_le_mul_of_nonneg_left (stiff_forward hb ha hz)
    (mul_pos o.factor_pos (Shape.L_pos o.r_gt)).le).trans ?_
  rw [mul_left_comm (o.factor*Shape.L o.r)]
  exact mul_le_mul_of_nonneg_left hh (mul_pos (stiff_forward_pos o) (stiff_margin_pos hz)).le

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_thermal_pos
#print axioms Kasumi.Impact.Echo.stiff_breadth
#print axioms Kasumi.Impact.Echo.stiff_closed
#print axioms Kasumi.Impact.Echo.stiff_heat_breadth
#print axioms Kasumi.Impact.Echo.stiff_heat_noise
#print axioms Kasumi.Impact.Echo.stiff_heat_exact
#print axioms Kasumi.Impact.Echo.stiff_heat_inverse
#print axioms Kasumi.Impact.Echo.stiff_heat_forward
