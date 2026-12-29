import ImpactDeterminant

/-! Quantitative pressure-space total positivity after removing the
observed piston velocity. This applies to any two pressure levels in
release, with no prior on the distance to a stationary point. -/
noncomputable section
namespace Kasumi.Impact.Echo

def liftSpeed (o : Shot) (a : Fluid) (x : ℝ) := response o a x - o.piston
def minorScale (o : Shot) :=
  (scale o)^2 * (1-halfWidth o) / (64*(modulus o)^3)

theorem minor_scale_pos (o : Shot) : 0 < minorScale o := by
  have hw : halfWidth o < 1 := by
    rw [halfWidth,div_lt_one (modulus_pos o),modulus]
    linarith only [o.d_lt]
  exact div_pos (mul_pos (sq_pos_of_pos (scale_pos o)) (sub_pos.mpr hw))
    (mul_pos (by norm_num) (pow_pos (modulus_pos o) 3))

variable {o : Shot} {a b : Fluid} {x y : ℝ} (ha : Fits o a) (hb : Fits o b)

include ha in
theorem liftSpeed_pos (hx : 0 ≤ x) (hd : x < o.d) : 0 < liftSpeed o a x := by
  have hk := (incident o a).post.curve_strict ((incident o a).domain (x := x) hx)
    (neg_neg_of_pos (incident o a).post.P_pos) (sub_neg.mpr hd)
  rw [Fluid.curve_zero,show (incident o a).d = o.d from rfl] at hk
  rw [liftSpeed,response,show (incident o a).v = o.piston from ha.v]
  linarith only [hk]

include ha hb

theorem pressure_minor (hab : a.g.γ < b.g.γ) (hx : 0 ≤ x) (hd : y ≤ o.d) (hxy : x ≤ y) :
    minorScale o * (b.g.γ-a.g.γ) * (o.d-y) * (y-x) * (o.d-x) ≤
      liftSpeed o b x * liftSpeed o a y - liftSpeed o b y * liftSpeed o a x := by
  have hp := (in_domain o (hx.trans hxy) hd).1
  have ht := (in_domain o hx (hxy.trans hd)).2
  have he : coord o y ≤ coord o x :=
    sub_le_sub_left (div_le_div_of_nonneg_right hxy (modulus_pos o).le) _
  have k := mul_le_mul_of_nonneg_left (speed_minor (shapes hb hab) hp ht he)
    (sq_nonneg (scale o))
  have hh : coord o x - coord o y = (y-x)/modulus o := by unfold coord; ring
  rw [coord_sum,coord_sum,hh] at k
  rw [minorScale,liftSpeed,liftSpeed,liftSpeed,liftSpeed,rarefaction ha hx (hxy.trans hd),
    rarefaction ha (hx.trans hxy) hd,rarefaction hb hx (hxy.trans hd),
    rarefaction hb (hx.trans hxy) hd]
  convert k using 1 <;> ring

theorem pressure_ratio (hab : a.g.γ < b.g.γ) (hx : 0 ≤ x) (hd : y < o.d) (hxy : x < y) :
    liftSpeed o a x / liftSpeed o a y < liftSpeed o b x / liftSpeed o b y := by
  have e := pressure_minor ha hb hab hx hd.le hxy.le
  have hm := mul_pos (mul_pos (mul_pos (mul_pos (minor_scale_pos o)
    (sub_pos.mpr hab)) (sub_pos.mpr hd)) (sub_pos.mpr hxy)) (sub_pos.mpr (hxy.trans hd))
  rw [div_lt_div_iff₀ (liftSpeed_pos ha (hx.trans hxy.le) hd) (liftSpeed_pos hb (hx.trans hxy.le) hd)]
  linarith only [e,hm]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.minor_scale_pos
#print axioms Kasumi.Impact.Echo.liftSpeed_pos
#print axioms Kasumi.Impact.Echo.pressure_minor
#print axioms Kasumi.Impact.Echo.pressure_ratio
