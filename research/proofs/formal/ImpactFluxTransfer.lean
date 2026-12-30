import ImpactShapeWeak

/-! A two-interval Cauchy argument. The denominator derivative and the denominator may both vanish at the left endpoint. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}


variable {f d u v : ℝ → ℝ}

theorem secant (hd : ∀ z, 0 < z → HasDerivAt f (d z) z)
    (hv : ∀ z, 0 < z → HasDerivAt u (v z) z)
    (ha : 1 ≤ x) (hb : x < y) :
    ∃ z ∈ Ioo x y, (u y-u x)*d z = (f y-f x)*v z :=
  exists_ratio_hasDerivAt_eq_ratio_slope f d hb
    (fun t ht => (hd t (zero_lt_one.trans_le (ha.trans ht.1))).continuousAt.continuousWithinAt)
    (fun t ht => hd t (zero_lt_one.trans (ha.trans_lt ht.1))) u v
    (fun t ht => (hv t (zero_lt_one.trans_le (ha.trans ht.1))).continuousAt.continuousWithinAt)
    (fun t ht => hv t (zero_lt_one.trans (ha.trans_lt ht.1)))

theorem transfer (hf : f 1 = 0) (hu : u 1 = 0)
    (hd : ∀ z, 0 < z → HasDerivAt f (d z) z)
    (hv : ∀ z, 0 < z → HasDerivAt u (v z) z)
    (hp : ∀ z, 1 < z → 0 < u z) (hv' : ∀ z, 1 < z → 0 < v z)
    (hm : StrictMonoOn (fun z => d z/v z) (Ioi 1)) :
    StrictMonoOn (fun z => f z/u z) (Ioi 1) := by
  intro a ha b hb hab
  change 1 < a at ha
  change 1 < b at hb
  obtain ⟨s,hs,he⟩ := secant hd hv le_rfl ha
  obtain ⟨t,ht,ht'⟩ := secant hd hv ha.le hab
  rw [hf,hu,sub_zero,sub_zero] at he
  have hi : 1 < t := ha.trans ht.1
  have hh := hm hs.1 hi (hs.2.trans ht.1)
  have h' : f a/u a < d t/v t := by
    rw [show f a/u a = d s/v s by
      rw [div_eq_div_iff (hp a ha).ne' (hv' s hs.1).ne',mul_comm (d s),he]]
    exact hh
  have hu' : u a < u b := by
    obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope u v hab
      (fun z hz => (hv z (zero_lt_one.trans (ha.trans_le hz.1))).continuousAt.continuousWithinAt)
      (fun z hz => hv z (zero_lt_one.trans (ha.trans hz.1)))
    have hc₀ := hv' c (ha.trans hc.1)
    rw [hc',lt_div_iff₀ (sub_pos.mpr hab),zero_mul] at hc₀
    exact sub_pos.mp hc₀
  rw [div_lt_div_iff₀ (hp a ha) (hv' t hi)] at h'
  rw [div_lt_div_iff₀ (hp a ha) (hp b hb)]
  apply lt_of_mul_lt_mul_right _ (hv' t hi).le
  linear_combination (mul_lt_mul_of_pos_right h' (sub_pos.mpr hu')) + u a*ht'

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.secant
#print axioms Kasumi.Impact.CubicFlux.transfer
