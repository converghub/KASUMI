import ImpactEchoKernel

/-! The two tangent slopes cross once. The deficit at mid-release
is bounded by a quadratic in the normalized amplitude. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

variable {a b h z : ℝ}

theorem ratio_deriv (p : Range a b h) (hz : z ∈ Icc (-h) h) :
    HasDerivAt (ratio a b h) ((b-a)*(1+z)/(2*(1-a*z)*(1-b*z))) z := by
  obtain ⟨ha,hb,_⟩ := domain p hz
  apply ((log_deriv h (p.first.trans p.order) hb).sub (log_deriv h p.first ha)).congr_deriv
  field_simp
  ring

theorem ratio_mono (p : Range a b h) : StrictMonoOn (ratio a b h) (Icc (-h) h) := by
  intro x hx y hy hxy
  have h : Icc x y ⊆ Icc (-h) h := Icc_subset_Icc hx.1 hy.2
  refine inc hxy (fun _ hu => ratio_deriv p (h hu)) (fun t ht => ?_)
  obtain ⟨ha,hb,hs⟩ := domain p (h (Ioo_subset_Icc_self ht))
  exact div_pos (mul_pos (sub_pos.mpr p.order) hs) (mul_pos (mul_pos zero_lt_two ha) hb)

theorem ratio_cont (p : Range a b h) : ContinuousOn (ratio a b h) (Icc (-h) h) :=
  fun _ hz => (ratio_deriv p hz).continuousAt.continuousWithinAt

theorem gap_deriv (p : Range a b h) (hz : z ∈ Icc (-h) h) :
    HasDerivAt (gap a b h) (density b h z - density a h z) z :=
  (speed_deriv h (p.first.trans p.order) (domain p hz).2.1).sub
    (speed_deriv h p.first (domain p hz).1)

theorem gap_cont (p : Range a b h) : ContinuousOn (gap a b h) (Icc (-h) h) :=
  fun _ hz => (gap_deriv p hz).continuousAt.continuousWithinAt

theorem gap_start (p : Range a b h) : gap a b h (-h) = 0 := by
  rw [gap,origin p.first p.width,origin (p.first.trans p.order) p.width,sub_self]

theorem base_deriv (p : Range a b h) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun v => ratio a b v 0) (-(b-a)*x/(2*(1+b*x)*(1+a*x))) x := by
  have ha := zero_lt_one.trans p.first
  have hb := ha.trans p.order
  have hA : 0 < 1+a*x := by positivity
  have hB : 0 < 1+b*x := by positivity
  have hd (g : ℝ) (hg : 0 < 1+g*x) : HasDerivAt (fun v => logSlope g v 0)
      (g/(1+g*x)/(2*g)) x := by
    simp only [logSlope,mul_zero,sub_zero,Real.log_one,zero_mul]
    simpa only [mul_one] using (((((hasDerivAt_id' x).const_mul g).const_add 1).log hg.ne').div_const (2*g))
  apply ((hd b hB).sub (hd a hA)).congr_deriv
  field_simp
  ring

theorem base (p : Range a b h) :
    0 < -ratio a b h 0 ∧ 0 ≤ ratio a b h 0 + (b-a)*h^2/4 := by
  have ho := sub_pos.mpr p.order
  have ha := zero_lt_one.trans p.first
  have hb := ha.trans p.order
  have e : ratio a b 0 0 = 0 := by simp [ratio,logSlope]
  constructor
  · simpa only [e,neg_zero] using inc p.width (fun x hx => (base_deriv p hx.1).neg) (fun x hx =>
      neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (neg_neg_of_pos ho) hx.1) (by have := hx.1; positivity)))
  have hd (x) (hx : x ∈ Icc 0 h) :=
    (base_deriv p hx.1).add ((((hasDerivAt_id' x).pow 2).const_mul (b-a)).div_const 4)
  have q := weakInc p.width.le hd (fun x hx => by
    have ht := hx.1
    have hA : 1 ≤ 1+a*x := le_add_of_nonneg_right (by positivity)
    have hB : 1 ≤ 1+b*x := le_add_of_nonneg_right (by positivity)
    have hl := one_le_mul_of_one_le_of_one_le hB hA
    rw [neg_mul,neg_div,neg_add_eq_sub,sub_nonneg,div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hl (mul_pos ho ht).le])
  simpa only [e,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero] using q

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.ratio_deriv
#print axioms Kasumi.Impact.Echo.ratio_mono
#print axioms Kasumi.Impact.Echo.ratio_cont
#print axioms Kasumi.Impact.Echo.gap_deriv
#print axioms Kasumi.Impact.Echo.gap_cont
#print axioms Kasumi.Impact.Echo.gap_start
#print axioms Kasumi.Impact.Echo.base_deriv
#print axioms Kasumi.Impact.Echo.base
