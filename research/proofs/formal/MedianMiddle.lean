import MedianCost

/-! When the two endpoint slopes are positive, the central cubic oscillation fits the same sharp allowance. No stationary point has to be computed. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

def spread {K : Type} [_root_.Field K] (a b : K) := (a/3)^2-pairSum a b/3

theorem centered_gradient (a b x : ℝ) :
    gradient a b x=3*((x-a/3)^2-spread a b) := by
  unfold gradient spread
  ring

theorem centered_value (a b x : ℝ) :
    value a b x-value a b (a/3)=(x-a/3)*((x-a/3)^2-3*spread a b) := by
  unfold value spread
  ring

theorem central_slope (hl : l≤t) (hr : t≤r) :
    gradient (l+t+r) (l^2+t^2+r^2) t≤0 := by
  rw [gradient_identity]
  simpa using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr hr)

theorem window_spread (ht : |t-v|≤d)
    (hm : (t-c)^2≤s) (hl : s<(v-d-c)^2) (hr : s<(v+d-c)^2) :
    s≤d^2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  rcases le_total v c with hv|hv
  · have hu : c≤v+d := by
      by_contra! hn
      have hw : (v+d-c)^2≤(t-c)^2 := by
        linarith only [mul_nonneg (show 0≤v+d-t by linarith only [h₂])
          (show 0≤2*c-t-(v+d) by linarith only [hn,h₂])]
      exact (not_le_of_gt hr (hw.trans hm)).elim
    exact hr.le.trans (pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith only [hv]) 2)
  have hu : v-d≤c := by
    by_contra! hn
    have hw : (v-d-c)^2≤(t-c)^2 := by
      linarith only [mul_nonneg (show 0≤t-(v-d) by linarith only [h₁])
        (show 0≤t+(v-d)-2*c by linarith only [hn,h₁])]
    exact (not_le_of_gt hl (hw.trans hm)).elim
  rw [←neg_sq (v-d-c)] at hl
  exact hl.le.trans (pow_le_pow_left₀ (by linarith only [hu]) (by linarith only [hv]) 2)

theorem cubic_center_bound (hd : 0≤d) (hm : x^2≤s) (hs : s≤d^2) :
    |x*(x^2-3*s)|≤2*d^3 := by
  rw [abs_mul,abs_of_nonpos (show x^2-3*s≤0 by linarith only [hm,sq_nonneg x])]
  have ha := abs_nonneg x
  have ht := mul_nonneg (sq_nonneg (d-|x|)) (add_nonneg (show 0≤2*d by positivity) ha)
  linarith only [ht,mul_le_mul_of_nonneg_left hs ha,
    congrArg (fun z : ℝ => |x| * z) (sq_abs x)]

theorem cubic_small (hd : 0≤d) (he : d≤1/4) : 2*d^3≤radius d := by
  rw [cost_narrow he]
  linarith only [mul_nonneg hd (mul_nonneg (show 0≤1-4*d by linarith only [he])
    (show 0≤1+2*d by positivity))]

theorem central_bound (hd : 0≤d) (he : d≤1/4) (ht : |t-v|≤d)
    (hm : gradient a b t≤0) (hl : 0<gradient a b (v-d)) (hr : 0<gradient a b (v+d)) :
    |value a b t-value a b (a/3)|≤radius d := by
  rw [centered_gradient] at hm hl hr
  have hp : (t-a/3)^2≤spread a b := by linarith only [hm]
  have hs := window_spread ht hp (by linarith only [hl]) (by linarith only [hr])
  rw [centered_value]
  exact (cubic_center_bound hd hp hs).trans (cubic_small hd he)

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.centered_gradient
#print axioms Kasumi.Buried.Moment.Higher.Median.centered_value
#print axioms Kasumi.Buried.Moment.Higher.Median.central_slope
#print axioms Kasumi.Buried.Moment.Higher.Median.window_spread
#print axioms Kasumi.Buried.Moment.Higher.Median.cubic_center_bound
#print axioms Kasumi.Buried.Moment.Higher.Median.cubic_small
#print axioms Kasumi.Buried.Moment.Higher.Median.central_bound
