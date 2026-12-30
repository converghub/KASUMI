import ImpactEntropicInflection

/-! Write the production as a positive affine transform of a secant
of W on the dimensionless coordinates x and y = gx. The sign of the
exponent derivative is fixed by the intercept of the tangent at y.
No singular derivative at g = 1 is needed. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Real Echo Set

variable {g x y : ℝ}

def W (y : ℝ) := (1-y)*L y/y
def Wp (y : ℝ) := 2/(y*(1+y)) - L y/y^2
def intercept (x y : ℝ) := Wp y * (y-x) - (W y-W x)
def secant (x y : ℝ) := x^2*((W y-W x)/(y-x)) + x*L x

theorem secant_eq (hg : 1 < g) (hx : 0 < x) : F g x = secant x (g*x) := by
  have hp := zero_lt_one.trans hg
  have hu := sub_pos.mpr hg
  rw [secant,W,W,F,J,show g*x-x = (g-1)*x by ring]
  field_simp
  ring

theorem secant_positive (hx : 0 < x) (hy : x < y) (hs : y < 1) : 0 < secant x y := by
  have hg := (one_lt_div hx).mpr hy
  have ht : (y/x)*x < 1 := by rw [div_mul_cancel₀ _ hx.ne']; exact hs
  have h := F_positive hg hx ht
  rwa [secant_eq hg hx,div_mul_cancel₀ _ hx.ne'] at h

theorem secant_cap (hx : 0 < x) (hs : x < 1) : secant x 1 = 0 := by
  have hg := (one_lt_div hx).mpr hs
  have h := F_cap hg
  rw [one_div_one_div,secant_eq hg hx,one_div_mul_cancel hx.ne'] at h
  exact h

theorem W_continuous (hy : 0 < y) : ContinuousAt W y := by
  have hm : ContinuousAt (fun t : ℝ => 1-t) y := continuousAt_const.sub (continuousAt_id' y)
  have hp : ContinuousAt (fun t : ℝ => 1+t) y := continuousAt_const.add (continuousAt_id' y)
  have he := continuous_weighted_log.continuousAt.comp (f := fun t : ℝ => 1-t) hm
  have h₀ : W = fun t => ((1-t)*log (1+t)-(1-t)*log (1-t))/t := by
    funext t
    rw [W,L,mul_sub]
  rw [h₀]
  exact ((hm.mul (hp.log (by positivity))).sub he).div (continuousAt_id' y) hy.ne'

theorem secant_continuous (hx : 0 < x) (hy : x < y) : ContinuousAt (secant x) y := by
  have hv : ContinuousAt (fun t : ℝ => t-x) y := (continuousAt_id' y).sub continuousAt_const
  exact (continuousAt_const.mul (((W_continuous (hx.trans hy)).sub continuousAt_const).div
    hv (sub_pos.mpr hy).ne')).add continuousAt_const

theorem W_deriv (hy : 0 < y) (hs : y < 1) : HasDerivAt W (Wp y) y := by
  have hp := sub_pos.mpr hs
  have ht : 0 < 1+y := by positivity
  have h := hasDerivAt_id' y
  apply (((h.const_sub 1).mul (L_deriv hy.le hs)).div h hy.ne').congr_deriv
  unfold Wp
  field_simp
  ring

theorem Wp_deriv (hy : 0 < y) (hs : y < 1) : HasDerivAt Wp (2*bend y/y^3) y := by
  have hp := sub_pos.mpr hs
  have ht : 0 < 1+y := by positivity
  have h := hasDerivAt_id' y
  have hd := (hasDerivAt_const y (2:ℝ)).div (h.mul (h.const_add 1)) (mul_pos hy ht).ne'
  apply (hd.sub ((L_deriv hy.le hs).div (h.pow 2) (sq_pos_of_pos hy).ne')).congr_deriv
  unfold bend approximation
  field_simp
  ring

theorem intercept_deriv (x : ℝ) (hy : 0 < y) (hs : y < 1) :
    HasDerivAt (intercept x) (2*bend y/y^3 * (y-x)) y := by
  apply (((Wp_deriv hy hs).mul ((hasDerivAt_id' y).sub_const x)).sub
    ((W_deriv hy hs).sub_const (W x))).congr_deriv
  ring

theorem secant_deriv (hx : 0 < x) (hy : x < y) (hs : y < 1) :
    HasDerivAt (secant x) (x^2 * (intercept x y / (y-x)^2)) y := by
  have hd := ((W_deriv (hx.trans hy) hs).sub_const (W x)).div
    ((hasDerivAt_id' y).sub_const x) (sub_pos.mpr hy).ne'
  apply ((hd.const_mul (x^2)).add_const (x*L x)).congr_deriv
  rw [intercept,mul_one]

theorem intercept_zero (x : ℝ) : intercept x x = 0 := by simp [intercept]

theorem intercept_positive (hx : 0 < x) (hy : x < y) (hs : y ≤ inflection) :
    0 < intercept x y := by
  have hu : y < 1 := hs.trans_lt (inflection_interval.2.trans (by norm_num))
  have h := inc hy
    (fun _ ht => intercept_deriv x (hx.trans_le ht.1) (ht.2.trans_lt hu)) (fun _ ht =>
      mul_pos (div_pos (mul_pos zero_lt_two (bend_left (hx.trans ht.1) (ht.2.trans_le hs)))
        (pow_pos (hx.trans ht.1) _)) (sub_pos.mpr ht.1))
  rwa [intercept_zero] at h

theorem intercept_decreases {z : ℝ} (hx : 0 < x) (hy : x ≤ y) (hi : inflection ≤ y)
    (hz : y < z) (hs : z < 1) : intercept x z < intercept x y := by
  have h := inc hz (fun _ ht =>
    (intercept_deriv x ((hx.trans_le hy).trans_le ht.1) (ht.2.trans_lt hs)).neg)
    (fun _ ht => neg_pos.mpr (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg zero_lt_two (bend_right (hi.trans_lt ht.1) (ht.2.trans hs)))
      (pow_pos ((hx.trans_le hy).trans ht.1) _)) (sub_pos.mpr (hy.trans_lt ht.1))))
  exact neg_lt_neg_iff.mp h

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.secant_eq
#print axioms Kasumi.Impact.Entropic.secant_positive
#print axioms Kasumi.Impact.Entropic.secant_cap
#print axioms Kasumi.Impact.Entropic.W_continuous
#print axioms Kasumi.Impact.Entropic.secant_continuous
#print axioms Kasumi.Impact.Entropic.W_deriv
#print axioms Kasumi.Impact.Entropic.Wp_deriv
#print axioms Kasumi.Impact.Entropic.intercept_deriv
#print axioms Kasumi.Impact.Entropic.secant_deriv
#print axioms Kasumi.Impact.Entropic.intercept_zero
#print axioms Kasumi.Impact.Entropic.intercept_positive
#print axioms Kasumi.Impact.Entropic.intercept_decreases
