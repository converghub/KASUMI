import ImpactEntropicShape
import ImpactCalibration

/-! Logarithmic mean of the post-shock temperature and the isentropic
reference temperature. The logarithmic derivative of its ratio to
the hotter temperature lies strictly between −1/2 and zero. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Real Set

def adjustment (x : ℝ) := log (1-exp (-x)) - log x
def adjustmentSlope (x : ℝ) := 1/(exp x-1)-1/x

variable {x y : ℝ} {a b : Fluid} {o : Shot}

theorem adjustment_deriv (hx : 0 < x) : HasDerivAt adjustment (adjustmentSlope x) x := by
  have h₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have h₂ := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  apply ((((hasDerivAt_id' x).neg.exp.const_sub 1).log h₁.ne').sub
    ((hasDerivAt_id' x).log hx.ne')).congr_deriv
  unfold adjustmentSlope
  rw [exp_neg]
  have h₀ := exp_pos x
  have he : 0 < 1-(exp x)⁻¹ := by rwa [←exp_neg]
  field_simp

theorem adjustment_negative (hx : 0 < x) : adjustmentSlope x < 0 := by
  have h := Real.add_one_lt_exp hx.ne'
  exact sub_neg.mpr (one_div_lt_one_div_of_lt hx (by linarith only [h]))

theorem exp_inequality (hx : 0 < x) : 0 < (x-2)*exp x + x + 2 := by
  have hd (t : ℝ) : HasDerivAt (fun z => (z-2)*exp z + z + 2)
      ((t-1)*exp t + 1) t := by
    have h := hasDerivAt_id' t
    apply (((((h.sub_const 2).mul h.exp).add h).add_const 2)).congr_deriv
    ring
  have h := inc hx (fun t _ => hd t) (fun t ht => by
    have he := mul_lt_mul_of_pos_right
      (Real.add_one_lt_exp (neg_ne_zero.mpr ht.1.ne')) (exp_pos t)
    rw [←exp_add,neg_add_cancel,exp_zero] at he
    linarith only [he])
  simpa only [sub_eq_add_neg,zero_add,exp_zero,mul_one,add_zero,neg_add_cancel] using h

theorem adjustment_lower (hx : 0 < x) : -(1/2) < adjustmentSlope x := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  unfold adjustmentSlope
  field_simp
  rw [lt_div_iff₀ (mul_pos hp hx)]
  linarith only [exp_inequality hx]

theorem adjustment_bounds (hx : 0 < x) (hy : x < y) :
    adjustment y < adjustment x ∧ x-y < 2*(adjustment y-adjustment x) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope adjustment adjustmentSlope hy
    (fun _ hu => (adjustment_deriv (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => adjustment_deriv (hx.trans hu.1))
  have hn := adjustment_negative (hx.trans ht.1)
  have hl := adjustment_lower (hx.trans ht.1)
  rw [he,div_lt_iff₀ (sub_pos.mpr hy),zero_mul,sub_neg] at hn
  rw [he,lt_div_iff₀ (sub_pos.mpr hy)] at hl
  exact ⟨hn,by linarith only [hl]⟩

theorem sigma_strict (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ) :
    a.σ o.d < b.σ o.d := by
  have hp := zero_lt_one.trans a.g.exponent
  have hh := (one_lt_div hp).mpr hg
  have he : b.g.γ/a.g.γ*(a.g.γ*halfWidth o) = b.g.γ*halfWidth o := by
    rw [←mul_assoc,div_mul_cancel₀ _ hp.ne']
  have hu := J_positive hh (mul_pos hp (positive o)) (he.trans_lt (admissible hb))
  rw [J,div_pos_iff_of_pos_right (sub_pos.mpr hh),sub_pos,lt_div_iff₀
    (zero_lt_one.trans hh),he] at hu
  apply (lt_mul_of_one_lt_left (a.σ_pos o.rise) hh).trans
  rw [sigma ha,sigma hb,mul_sub,←mul_assoc _ a.g.γ,
    div_mul_cancel₀ _ hp.ne',sub_lt_sub_iff_right,mul_comm]
  exact hu

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.adjustment_deriv
#print axioms Kasumi.Impact.Entropic.adjustment_negative
#print axioms Kasumi.Impact.Entropic.exp_inequality
#print axioms Kasumi.Impact.Entropic.adjustment_lower
#print axioms Kasumi.Impact.Entropic.adjustment_bounds
#print axioms Kasumi.Impact.Entropic.sigma_strict
