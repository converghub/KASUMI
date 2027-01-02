import medium_rv_range

/-! A lower bound in the compression fraction c/(1+c). The polynomial
integral includes both the compression and the re-expansion. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Set

variable {c d u : ℝ}

theorem separation_integral (u : ℝ) :
    (∫ r in (-1:ℝ)..u, (r^2-u^2)^2*r^2) =
      4/175 + (u^2-3/5)^2/3 + 8*u^7/105 := by
  have hd (x : ℝ) (_ : x ∈ uIcc (-1:ℝ) u) :
      HasDerivAt (fun y => y^7/7 - 2*u^2*y^5/5 + u^4*y^3/3) ((x^2-u^2)^2*x^2) x := by
    refine ((((hasDerivAt_pow 7 x).div_const 7).sub
      (((hasDerivAt_pow 5 x).const_mul (2*u^2)).div_const 5)).add
        (((hasDerivAt_pow 3 x).const_mul (u^4)).div_const 3)).congr_deriv ?_
    norm_num
    ring
  have hi : Continuous (fun r : ℝ => (r^2-u^2)^2*r^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  ring

theorem separation_kernel (hc : 0 < c) (hcd : c ≤ d) (u r : ℝ) (hr : r^2 ≤ 1) :
    (d/(1+d)-c/(1+c))*((r^2-u^2)^2*r^2) ≤
      (1+c*u^2)*kernel c u r - (1+d*u^2)*kernel d u r := by
  have hd := hc.trans_le hcd
  have hs : d/(1+d)-c/(1+c) = (d-c)/((1+c)*(1+d)) := by
    field_simp
    ring
  have he : (1+c*u^2)*kernel c u r - (1+d*u^2)*kernel d u r =
      (d-c)*((r^2-u^2)^2*r^2) / ((1+c*r^2)*(1+d*r^2)) := by
    rw [normalized_kernel hc.le, normalized_kernel hd.le, add_sub_add_left_eq_sub]
    have hp : 0 < 1+c*r^2 := by positivity
    have hq : 0 < 1+d*r^2 := by positivity
    field_simp
    ring
  rw [he, hs, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hcd) (by positivity))
    (by positivity) ?_
  exact mul_le_mul (add_le_add le_rfl (mul_le_of_le_one_right hc.le hr))
    (add_le_add le_rfl (mul_le_of_le_one_right hd.le hr)) (by positivity) (by positivity)

theorem normalized_separation_precise (hc : 0 < c) (hcd : c ≤ d) (hu : u ∈ Icc (0:ℝ) 1) :
    (d/(1+d)-c/(1+c)) * (4/175 + (u^2-3/5)^2/3 + 8*u^7/105) ≤
      normalized c u - normalized d u := by
  have hd := hc.trans_le hcd
  have hi : Continuous (fun r : ℝ => (d/(1+d)-c/(1+c))*((r^2-u^2)^2*r^2)) := by fun_prop
  have hl : Continuous (fun r => (1+c*u^2)*kernel c u r) :=
    continuous_const.mul (kernel_continuous hc.le u)
  have hr : Continuous (fun r => (1+d*u^2)*kernel d u r) :=
    continuous_const.mul (kernel_continuous hd.le u)
  rw [← separation_integral, normalized, normalized, moment, moment,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on (by linarith [hu.1]) (hi.intervalIntegrable _ _)
    ((hl.sub hr).intervalIntegrable _ _) ?_
  intro r hr'
  exact separation_kernel hc hcd u r (by nlinarith [hr'.1, hr'.2.trans hu.2])

theorem normalized_separation (hc : 0 < c) (hcd : c ≤ d) (hu : u ∈ Icc (0:ℝ) 1) :
    (4/175)*(d/(1+d)-c/(1+c)) ≤ normalized c u - normalized d u := by
  have hd := hc.trans_le hcd
  have hs : 0 ≤ d/(1+d)-c/(1+c) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [mul_comm]
  have hp := hu.1
  exact (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) hs).trans
    (normalized_separation_precise hc hcd hu)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.separation_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.separation_kernel
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.normalized_separation_precise
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.normalized_separation
