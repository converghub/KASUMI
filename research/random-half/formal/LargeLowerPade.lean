import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A rational majorant for the logarithm of the hyperbolic cosine.
This saves a substantial amount on the largest transport coefficients. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

namespace Tilt
open Real

def price (x : ℝ) := (30*x^2+3*x^4)/(60+16*x^2)
def slope (x : ℝ) := (3600*x+720*x^3+96*x^5)/(60+16*x^2)^2
def curve (x : ℝ) := (216000-43200*x^2+17280*x^4+1536*x^6)/(60+16*x^2)^3

theorem price_pos (x : ℝ) : 0 ≤ price x := by unfold price; positivity
theorem price_zero : price 0 = 0 := by simp [price]
theorem price_neg (x : ℝ) : price (-x) = price x := by unfold price; ring

theorem price_deriv (x : ℝ) : HasDerivAt price (slope x) x := by
  let h := hasDerivAt_id' x
  have hd : 60+16*x^2 ≠ 0 := by positivity
  convert ((((h.pow 2).const_mul 30).add ((h.pow 4).const_mul 3)).div
    (((h.pow 2).const_mul 16).const_add 60) hd) using 1
  unfold slope
  ring

theorem slope_deriv (x : ℝ) : HasDerivAt slope (curve x) x := by
  let h := hasDerivAt_id' x
  have hd : 60+16*x^2 ≠ 0 := by positivity
  convert ((((h.const_mul 3600).add ((h.pow 3).const_mul 720)).add
    ((h.pow 5).const_mul 96)).div
      ((((h.pow 2).const_mul 16).const_add 60).pow 2) (pow_ne_zero 2 hd)) using 1
  unfold curve
  field_simp
  ring

theorem residual (x : ℝ) : 0 ≤ curve x + (slope x)^2 - 1 := by
  have he : curve x + (slope x)^2 - 1 =
      (595200*x^6+97280*x^8+9216*x^10)/(60+16*x^2)^4 := by
    have hd : 60+16*x^2 ≠ 0 := by positivity
    unfold curve slope
    field_simp
    ring
  rw [he]
  positivity

private theorem ode {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (slope x-1)*exp (price x) + exp (-x) := by
  let f := fun y => (slope y-1)*exp (price y+y)
  have hd (y : ℝ) : HasDerivAt f ((curve y+(slope y)^2-1)*exp (price y+y)) y := by
    convert (((slope_deriv y).sub_const 1).mul ((price_deriv y).add (hasDerivAt_id' y)).exp)
      using 1
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; exact mul_nonneg (residual y) (exp_pos _).le)
  have h := hm hx
  have h0 : f 0 = -1 := by simp [f,slope,price_zero]
  rw [h0] at h
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (-x)).le
  unfold f at hh
  rw [mul_assoc,← exp_add,add_neg_cancel_right] at hh
  linarith only [hh]

theorem price_bound_pos {x : ℝ} (hx : 0 ≤ x) :
    exp x + exp (-x) ≤ 2*exp (price x) := by
  let f := fun y => 2*exp (price y-y) - exp (-y-y)
  have hd (y : ℝ) : HasDerivAt f (2*((slope y-1)*exp (price y)+exp (-y))*exp (-y)) y := by
    convert ((((price_deriv y).sub (hasDerivAt_id' y)).exp.const_mul 2).sub
      (((hasDerivAt_id' y).neg.sub (hasDerivAt_id' y)).exp)) using 1
    simp only [sub_eq_add_neg,exp_add]
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(hd y).deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) (ode (Set.mem_Ici.mp (interior_subset hy))))
      (exp_pos _).le
  have h := hm (Set.left_mem_Ici) hx hx
  have h0 : f 0 = 1 := by norm_num [f,price_zero]
  rw [h0] at h
  have hh := mul_le_mul_of_nonneg_right h (exp_pos x).le
  unfold f at hh
  rw [sub_mul,mul_assoc,← exp_add,← exp_add,sub_add_cancel,sub_add_cancel] at hh
  linarith only [hh]

theorem price_bound (x : ℝ) : exp x + exp (-x) ≤ 2*exp (price x) := by
  rcases le_total 0 x with h|h
  · exact price_bound_pos h
  simpa only [neg_neg,price_neg,add_comm] using price_bound_pos (neg_nonneg.mpr h)

theorem pair_bound {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (x : ℝ) :
    exp x + exp (-x) - 2 ≤ 4*c*(exp (2*(price (x/2)/c))-1) := by
  have hh := pow_le_pow_left₀ (by positivity) (price_bound (x/2)) 2
  rw [add_sq,mul_pow,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,
    mul_assoc,← exp_add,add_neg_cancel,exp_zero] at hh
  push_cast at hh
  rw [show 2*(x/2)=x by ring,show 2 * -(x/2) = -x by ring] at hh
  have hv := convexOn_exp.2 (Set.mem_univ (2*(price (x/2)/c))) (Set.mem_univ (0:ℝ))
    hc.le (sub_nonneg.mpr hc') (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at hv
  rw [show c * (2*(price (x/2)/c)) = 2*price (x/2) by field_simp] at hv
  linarith only [hh,hv]

end Tilt

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Tilt.price_bound
#print axioms Kasumi.Grid.Large.Tilt.pair_bound
