import ImpactFluxTransfer

/-! Cubic in relative volume loss. The denominator r⁻¹(r−1)³ vanishes to the same order as the irreversible heat shape at weak compression. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}


def cubic (x : ℝ) := (x-1)^3/x
def slope (x : ℝ) := (x-1)^2*(2*x+1)/x^2
def bend (x : ℝ) := 2*(x-1)*(x^2+x+1)/x^3

theorem d_cubic (x : ℝ) (hx : 0 < x) : HasDerivAt cubic (slope x) x := by
  have h := hasDerivAt_id' x
  convert (((h.sub_const 1).pow 3).div h hx.ne') using 1
  norm_num [slope]
  field_simp
  ring

theorem d_slope (x : ℝ) (hx : 0 < x) : HasDerivAt slope (bend x) x := by
  have h := hasDerivAt_id' x
  convert ((((h.sub_const 1).pow 2).mul ((h.const_mul 2).add_const 1)).div
    (h.pow 2) (pow_ne_zero 2 hx.ne')) using 1
  norm_num [bend]
  field_simp
  ring

theorem cubic_pos (x : ℝ) (hx : 1 < x) : 0 < cubic x := by
  have := sub_pos.mpr hx
  unfold cubic
  positivity

theorem slope_pos (x : ℝ) (hx : 1 < x) : 0 < slope x := by
  have := sub_pos.mpr hx
  unfold slope
  positivity

theorem bend_pos (x : ℝ) (hx : 1 < x) : 0 < bend x := by
  have := sub_pos.mpr hx
  unfold bend
  positivity

def normalized (g x : ℝ) := (6/(g+1))*(F g x / cubic x)

theorem transform (hx : 1 < x) :
    Frr g x / bend x = (g+1)/2 * (x^(g-1) / (1+x⁻¹+(x⁻¹)^2)) := by
  have ha := zero_lt_one.trans hx
  have hb := sub_pos.mpr hx
  have he : x^(g-1) = x^(g-2)*x := by
    rw [←Real.rpow_add_one ha.ne',show g-2+1=g-1 by ring]
  rw [he,Frr,bend]
  field_simp
  ring

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.d_cubic
#print axioms Kasumi.Impact.CubicFlux.d_slope
#print axioms Kasumi.Impact.CubicFlux.cubic_pos
#print axioms Kasumi.Impact.CubicFlux.slope_pos
#print axioms Kasumi.Impact.CubicFlux.bend_pos
#print axioms Kasumi.Impact.CubicFlux.transform
