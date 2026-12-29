import ImpactEchoScale

/-! The interface pressure is observable. Express the unique mismatch
giving equal pressures for different gases in terms of this quantity. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def response (o : Shot) (a : Fluid) (x : ℝ) :=
  (incident o a).v - (incident o a).post.curve (x-o.d)

variable {o : Shot} {a b : Fluid} {x : ℝ} (ha : Fits o a) (hb : Fits o b)

theorem transmitted (L : Load) (hx : 0 ≤ x) :
    (incident o a).star L = x ↔ L.v x = response o a x := by
  let i := incident o a
  constructor
  · rintro rfl
    exact i.speed L
  intro h
  apply (i.strict L).injOn (i.star_pos L).le hx
  rw [i.star_eq L,Incident.residual,h]
  change (0:ℝ) = i.post.curve (x-o.d) + (i.v - i.post.curve (x-o.d)) - i.v
  ring

include ha in
theorem reduces (hp : 0 ≤ x) (hx : x ≤ o.d) : o.piston ≤ response o a x := by
  have hc := (incident o a).post.curve_strict.monotoneOn
    ((incident o a).domain (x := x) hp) (neg_neg_of_pos (incident o a).post.P_pos)
    (sub_nonpos.mpr hx)
  rw [Fluid.curve_zero] at hc
  rw [response,show (incident o a).v = o.piston from ha.v]
  exact (le_sub_self_iff _).mpr hc

include ha in
theorem rarefaction (hp : 0 ≤ x) (hx : x ≤ o.d) :
    response o a x = o.piston + scale o * speed a.g.γ (halfWidth o) (coord o x) := by
  have hg := zero_lt_one.trans a.g.exponent
  have hz := sub_pos.mpr ((mul_le_mul_of_nonneg_left (in_domain o hp hx).2 hg.le).trans_lt
    (admissible ha))
  rw [response,Fluid.curve_expand _ (sub_nonpos.mpr hx),show (incident o a).v = o.piston from ha.v,
    Fluid.rarefy,state_ratio ha,post_speed ha,speed_formula a.g.exponent (positive o) hz,
    Fluid.expansion,show (incident o a).post.g = a.g from rfl]
  ring

include ha in
theorem post_line (x : ℝ) :
    (incident o a).post.K (x-o.d) = o.K - o.d + (a.g.γ+1)/2*x := by
  rw [Fluid.K,Fluid.B,post_modulus ha,mul_add,mul_one,mul_left_comm _ a.g.γ,width_eq,
    show (incident o a).post.g = a.g from rfl,modulus]
  ring

include ha hb in
theorem compression_strict (hg : a.g.γ < b.g.γ) (hx : o.d < x) :
    response o a x < response o b x := by
  have hd := sub_pos.mpr hx
  have hs : (incident o a).post.Z (x-o.d) < (incident o b).post.Z (x-o.d) := by
    have hu := mul_pos o.density (zero_lt_one.trans o.r_gt)
    rw [Fluid.Z,Fluid.Z,post_density ha,post_density hb,post_line ha,post_line hb]
    apply Real.sqrt_lt_sqrt
    · exact (mul_pos hu (by rw [←post_line ha]; exact Fluid.K_pos _ hd.le)).le
    apply mul_lt_mul_of_pos_left _ hu
    exact add_lt_add_left (mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (add_lt_add_right hg _) zero_lt_two) (o.rise.trans hx)) _
  rw [response,response,Fluid.curve_compress _ hd.le,Fluid.curve_compress _ hd.le,
    show (incident o a).v = o.piston from ha.v,show (incident o b).v = o.piston from hb.v]
  exact sub_lt_sub_left (div_lt_div_of_pos_left hd (Fluid.Z_pos _ hd.le) hs) _

theorem star_equal (L : Load) :
    (incident o a).star L = (incident o b).star L ↔
    response o a ((incident o a).star L) = response o b ((incident o a).star L) := by
  have hx := ((incident o a).star_pos L).le
  rw [←(transmitted L hx).mp (rfl : (incident o a).star L = _),←transmitted L hx,eq_comm]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.transmitted
#print axioms Kasumi.Impact.Echo.reduces
#print axioms Kasumi.Impact.Echo.rarefaction
#print axioms Kasumi.Impact.Echo.post_line
#print axioms Kasumi.Impact.Echo.compression_strict
#print axioms Kasumi.Impact.Echo.star_equal
