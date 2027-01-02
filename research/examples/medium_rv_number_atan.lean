import medium_rv_moment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Closed form for the unit-parameter gap and a rational polynomial
enclosure of the correction to the angle π/4. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Real Set

theorem gap_one_value (u : ℝ) :
    gap 1 u = (1+u^3)/(3*(1+u^2)) - (u+1) + π/4 + arctan u := by
  have hd (x : ℝ) (_ : x ∈ uIcc (-1:ℝ) u) :
      HasDerivAt (fun y => y - arctan y) (weight 1 x) x := by
    refine ((hasDerivAt_id' x).sub (hasDerivAt_arctan x)).congr_deriv ?_
    rw [weight, Radial.scale, one_mul]
    have hp : 0 < 1+x^2 := by positivity
    field_simp
  rw [gap, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((weight_continuous one_pos).intervalIntegrable _ _), Radial.scale, one_mul,
    arctan_neg, arctan_one]
  ring

theorem gap_one_reduced {u : ℝ} (hu : 0 ≤ u) :
    gap 1 u = (1+u^3)/(3*(1+u^2)) - (u+1) + π/2 - arctan ((1-u)/(1+u)) := by
  have h := arctan_add (show (1:ℝ)*(-u) < 1 by linarith)
  rw [arctan_one, arctan_neg, one_mul, sub_neg_eq_add, ← sub_eq_add_neg 1 u] at h
  rw [gap_one_value, ← h]
  ring

def atanUpper (x : ℝ) :=
  x - x^3/3 + x^5/5 - x^7/7 + x^9/9 - x^11/11 + x^13/13 - x^15/15 + x^17/17

theorem atan_residual_rate (x : ℝ) :
    HasDerivAt (fun y => atanUpper y - arctan y) (x^18/(1+x^2)) x := by
  have h₁ := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
    ((hasDerivAt_pow 5 x).div_const 5)
  have h₂ := (h₁.sub ((hasDerivAt_pow 7 x).div_const 7)).add ((hasDerivAt_pow 9 x).div_const 9)
  have h₃ := (h₂.sub ((hasDerivAt_pow 11 x).div_const 11)).add ((hasDerivAt_pow 13 x).div_const 13)
  have h₄ := (h₃.sub ((hasDerivAt_pow 15 x).div_const 15)).add ((hasDerivAt_pow 17 x).div_const 17)
  refine (h₄.sub (hasDerivAt_arctan x)).congr_deriv ?_
  norm_num
  have hp : 0 < 1+x^2 := by positivity
  field_simp
  ring

theorem atan_enclosure {x : ℝ} (hx : 0 ≤ x) :
    atanUpper x - x^19/19 ≤ arctan x ∧ arctan x ≤ atanUpper x := by
  have hd (t : ℝ) : HasDerivAt (fun y => y^19/19 - (atanUpper y - arctan y))
      (t^20/(1+t^2)) t := by
    refine (((hasDerivAt_pow 19 t).div_const 19).sub (atan_residual_rate t)).congr_deriv ?_
    norm_num
    have hp : 0 < 1+t^2 := by positivity
    field_simp
    ring
  have hm : Monotone (fun y => y^19/19 - (atanUpper y - arctan y)) :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; positivity)
  have hn : Monotone (fun y => atanUpper y - arctan y) :=
    monotone_of_deriv_nonneg (fun t => (atan_residual_rate t).differentiableAt)
      (fun t => by rw [(atan_residual_rate t).deriv]; positivity)
  have h₀ : atanUpper 0 = 0 := by norm_num [atanUpper]
  have hl := hm hx
  have hr := hn hx
  simp only [h₀, arctan_zero, zero_pow (by decide : 19 ≠ 0), zero_div, sub_zero] at hl hr
  constructor <;> linarith only [hl,hr]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_one_value
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_one_reduced
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.atan_residual_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.atan_enclosure
