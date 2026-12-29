import ImpactTwin

/-! The gas with larger exponent has a strictly wider release on
both sides. The quarter-pressure cut forces the common increase in
axial velocity to dominate the difference of incoming sound speeds. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b : Fluid} {S T : Stack}

theorem strong_release {a b h z : ℝ} (p : Range a b h) (hz : z ∈ Ioc (h/2) h) :
    h < speed a h z := by
  have hp := p.width
  have ht : -h < z := by linarith only [hp,hz.1]
  have hi : 2/3 < density a h (-h) := by
    have he := volume_initial p.first hp
    unfold specificVolume at he
    have ha := (mul_lt_mul_of_pos_right p.order hp).trans p.sound
    have hr : 0 < density a h (-h) := Real.exp_pos _
    have hs := mul_lt_mul_of_pos_right (show 1-a*(-h) < 2 by linarith only [ha])
      (sq_pos_of_pos hr)
    rw [he] at hs
    nlinarith only [hr,hs]
  have hd {x : ℝ} (hx : x ∈ Icc (-h) z) : 0 < 1-a*x :=
    (domain p ⟨hx.1,hx.2.trans hz.2⟩).1
  have hl (x : ℝ) (hx : x ∈ Ioo (-h) z) : 0 < density a h x - 2/3 := by
    have hr {t : ℝ} (ht : t ∈ Icc (-h) x) := hd ⟨ht.1,ht.2.trans hx.2.le⟩
    exact sub_pos.mpr (hi.trans (inc hx.1 (fun _ h' => slope_deriv h p.first (hr h'))
      (fun _ h' => curvature_pos h p.first (hr (Ioo_subset_Icc_self h')))))
  have hk := inc ht (fun t he => (speed_deriv h p.first (hd he)).sub
    ((hasDerivAt_id' t).const_mul (2/3))) (by simpa only [mul_one] using hl)
  rw [origin p.first hp] at hk
  linarith only [hk,hz.1]

theorem root_gap {a b h : ℝ} (p : Range a b h) :
    Real.sqrt (1+b*h) - Real.sqrt (1+a*h) < (b-a)/2*h := by
  have ha := zero_lt_one.trans p.first
  have hb := ha.trans p.order
  have hp := p.width
  have hu : 1 < Real.sqrt (1+a*h) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one
      (lt_add_of_pos_right 1 (mul_pos ha hp))
  have hv : 1 < Real.sqrt (1+b*h) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one
      (lt_add_of_pos_right 1 (mul_pos hb hp))
  have hm := Real.sqrt_lt_sqrt (show 0 ≤ 1+a*h by positivity)
    (add_lt_add_left (mul_lt_mul_of_pos_right p.order hp) 1)
  have hx := mul_lt_mul_of_pos_left (show 2 < Real.sqrt (1+b*h) + Real.sqrt (1+a*h)
    by linarith only [hu,hv]) (sub_pos.mpr hm)
  nlinarith only [hx,Real.sq_sqrt (show 0 ≤ 1+a*h by positivity),
    Real.sq_sqrt (show 0 ≤ 1+b*h by positivity)]

theorem fan_span (i : Incident) (L : Load) (hn : i.delta L < 0) :
    i.tip L = i.rear L + (i.post.g.γ+1)/2 * (i.velocity L-i.v) := by
  rw [Incident.tip,if_pos hn,i.rear_fan L hn,i.speed_fan L hn.le,
    Fan.head,Fan.tail,Fan.uStar,Fan.cStar]
  have h := sub_pos.mpr i.post.g.exponent
  field_simp
  ring

theorem fan_wide (i : Incident) (L : Load) (hn : i.delta L < 0) : i.rear L < i.tip L := by
  rw [Incident.tip,if_pos hn,i.rear_fan L hn]
  exact (Fan.ordered _ _ (i.range L) hn).1

namespace Twin

variable (p : Twin o a b S T)
include p

theorem gain : scale o * halfWidth o < S.water.v - o.piston := by
  have hs : (incident o a).star S.liquid.load = S.water.d := by rw [←p.gas]; rfl
  have hx : S.water.d < o.d := p.small.trans (by linarith [o.rise])
  have hz : halfWidth o / 2 < coord o S.water.d := by
    apply (Echo.order o).lt_iff_lt.mp
    rw [coordinate,pressure,←mul_div_assoc,width_eq]
    linarith only [p.small]
  have ht := strong_release (shapes p.second p.order)
    ⟨hz,(in_domain o S.water.strong.le hx.le).2⟩
  have hu : S.water.v = S.liquid.load.v S.water.d := S.gas.transmit_v _
  rw [hu,(transmitted _ S.water.strong.le).mp hs,rarefaction p.first S.water.strong.le hx.le,
    add_sub_cancel_left]
  exact mul_lt_mul_of_pos_left ht (scale_pos o)

theorem tips : S.gas.tip S.liquid.load < T.gas.tip T.liquid.load := by
  have hm := mul_lt_mul_of_pos_left (root_gap (shapes p.second p.order)) (scale_pos o)
  have hx := mul_lt_mul_of_pos_left p.gain
    (div_pos (sub_pos.mpr p.order) zero_lt_two)
  have h₁ : S.gas.velocity S.liquid.load = S.water.v := (S.gas.transmit_v _).symm
  have h₂ : T.gas.velocity T.liquid.load = S.water.v :=
    (T.gas.transmit_v _).symm.trans (congrArg Incident.v p.common.water.symm)
  rw [fan_span _ _ p.released.1,fan_span _ _ p.released.2,h₁,h₂,
    S.gas.rear_fan _ p.released.1,T.gas.rear_fan _ p.released.2,p.gas,p.other,
    Fan.head,Fan.head,show (incident o a).v = o.piston from p.first.v,
    show (incident o b).v = o.piston from p.second.v,post_speed p.first,post_speed p.second,
    show (incident o a).post.g = a.g from rfl,show (incident o b).post.g = b.g from rfl]
  linarith only [hm,hx]

theorem nested :
    T.gas.rear T.liquid.load < S.gas.rear S.liquid.load ∧
    S.gas.rear S.liquid.load < S.gas.tip S.liquid.load ∧
    S.gas.tip S.liquid.load < T.gas.tip T.liquid.load ∧
    T.gas.tip T.liquid.load < S.water.v :=
  ⟨p.heads,fan_wide _ _ p.released.1,p.tips,
    (T.gas.rear_order _).2.trans_eq
      ((T.gas.transmit_v _).symm.trans (congrArg Incident.v p.common.water.symm))⟩

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.strong_release
#print axioms Kasumi.Impact.Echo.root_gap
#print axioms Kasumi.Impact.Echo.fan_span
#print axioms Kasumi.Impact.Echo.fan_wide
#print axioms Kasumi.Impact.Echo.Twin.gain
#print axioms Kasumi.Impact.Echo.Twin.tips
#print axioms Kasumi.Impact.Echo.Twin.nested
