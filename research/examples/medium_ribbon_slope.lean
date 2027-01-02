import medium_ribbon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Real Filter Set
open scoped Topology RealInnerProductSpace NNReal

theorem ribbon_cosh_bound (y : ℝ) : 2 + y^2 ≤ exp y + exp (-y) := by
  have h : (y/2)^2 ≤ sinh (y/2)^2 := by
    rcases le_total 0 (y/2) with hy|hy
    · exact pow_le_pow_left₀ hy (self_le_sinh_iff.mpr hy) 2
    · nlinarith only [hy, sinh_le_self_iff.mpr hy]
  have he := cosh_two_mul (y/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_eq,cosh_sq'] at he
  linarith only [he,h]

theorem ribbon_fraction_bound {x : ℝ} (hp : 0 < x) (hl : x < 1) :
    x⁻¹^2 + (1-x)⁻¹^2 ≤ 2 * (2 + exp (x⁻¹ - (1-x)⁻¹) + exp (-(x⁻¹ - (1-x)⁻¹))) := by
  have h := sub_pos.mpr hl
  let a := x⁻¹
  let b := (1-x)⁻¹
  have hs : a + b = a*b := by unfold a b; field_simp
  have hb : 4 ≤ a+b := by
    unfold a b
    field_simp
    rw [le_div_iff₀ (mul_pos hp h)]
    nlinarith only [sq_nonneg (2*x-1)]
  have hm := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (show 2 ≤ a+b by linarith only [hb]))
  change a^2 + b^2 ≤ 2 * (2 + exp (a-b) + exp (-(a-b)))
  linarith only [hs,hm,ribbon_cosh_bound (a-b)]

theorem ribbon_glue_deriv (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹^2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

theorem ribbon_transition_deriv (x : ℝ) :
    deriv smoothTransition x =
      (x⁻¹^2 + (1-x)⁻¹^2) * (expNegInvGlue x * expNegInvGlue (1-x)) /
        (expNegInvGlue x + expNegInvGlue (1-x))^2 := by
  have hd := ribbon_glue_deriv x
  have hw := (ribbon_glue_deriv (1-x)).comp x ((hasDerivAt_id' x).const_sub 1)
  have hs := (hd.div (hd.add hw) (smoothTransition.pos_denom x).ne').deriv
  apply hs.trans
  simp only [Function.comp_apply]
  ring

theorem ribbon_exp_pair (a b : ℝ) :
    (2 + exp (a-b) + exp (-(a-b))) * (exp (-a) * exp (-b)) =
      (exp (-a) + exp (-b))^2 := by
  have h1 : exp (a-b) * (exp (-a) * exp (-b)) = exp (-b)^2 := by
    rw [← exp_add, ← exp_add,pow_two,← exp_add]
    congr 1
    ring
  have h2 : exp (-(a-b)) * (exp (-a) * exp (-b)) = exp (-a)^2 := by
    rw [← exp_add, ← exp_add,pow_two,← exp_add]
    congr 1
    ring
  rw [add_mul,add_mul,h1,h2]
  ring

theorem ribbon_transition_bound (x : ℝ) : |deriv smoothTransition x| ≤ 2 := by
  rw [ribbon_transition_deriv]
  rcases le_or_gt x 0 with hx|hx
  · simp [expNegInvGlue.zero_of_nonpos hx]
  rcases le_or_gt 1 x with hl|hl
  · simp [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hl)]
  have hh := sub_pos.mpr hl
  simp only [expNegInvGlue,if_neg (not_le.mpr hx),if_neg (not_le.mpr hh)]
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (ribbon_fraction_bound hx hl) (by positivity)).trans_eq ?_
  rw [mul_assoc, ribbon_exp_pair]

theorem ribbon_lipschitz (u v : ℝ) : |smoothTransition u - smoothTransition v| ≤ 2 * |u-v| := by
  have hd : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n:=1)).differentiable (by norm_num)
  have hl : LipschitzWith 2 smoothTransition := by
    apply lipschitzWith_of_nnnorm_deriv_le hd
    intro x
    rw [← NNReal.coe_le_coe,coe_nnnorm, Real.norm_eq_abs]
    exact_mod_cast ribbon_transition_bound x
  simpa only [Real.dist_eq,NNReal.coe_ofNat] using hl.dist_le_mul u v

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.ribbon_cosh_bound
#print axioms Kasumi.FreeBoundary.Medium.ribbon_fraction_bound
#print axioms Kasumi.FreeBoundary.Medium.ribbon_glue_deriv
#print axioms Kasumi.FreeBoundary.Medium.ribbon_transition_deriv
#print axioms Kasumi.FreeBoundary.Medium.ribbon_exp_pair
#print axioms Kasumi.FreeBoundary.Medium.ribbon_transition_bound
#print axioms Kasumi.FreeBoundary.Medium.ribbon_lipschitz
