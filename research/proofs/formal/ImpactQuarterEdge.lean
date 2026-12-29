import ImpactQuarterSign

/-! The high-amplitude endpoint of the quarter-pressure comparison.
The endpoint is also sharp in the infinite-exponent limit. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

def edge (r : ℝ) := (2-r)*((4:ℝ)^r-1) - 2*r*(1-2*r)*Real.log 4 - 6*r^2
def edge₁ (r : ℝ) := (2-r)*((4:ℝ)^r*Real.log 4) - ((4:ℝ)^r-1) -
  2*(1-4*r)*Real.log 4 - 12*r
def edge₂ (r : ℝ) := (2-r)*((4:ℝ)^r*Real.log 4^2) - 2*((4:ℝ)^r*Real.log 4) +
  8*Real.log 4 - 12
def edge₃ (r : ℝ) := ((2-r)*Real.log 4 - 3)*((4:ℝ)^r*Real.log 4^2)

theorem power_d (r : ℝ) : HasDerivAt (fun x : ℝ => (4:ℝ)^x) ((4:ℝ)^r*Real.log 4) r := by
  simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4)]
  simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (Real.log 4)).exp

theorem edge_first (r : ℝ) : HasDerivAt edge (edge₁ r) r := by
  have h := hasDerivAt_id' r
  apply ((((h.const_sub 2).mul ((power_d r).sub_const 1)).sub
    (((h.const_mul 2).mul ((h.const_mul 2).const_sub 1)).mul_const (Real.log 4))).sub
      ((h.pow 2).const_mul 6)).congr_deriv
  unfold edge₁
  ring

theorem edge_second (r : ℝ) : HasDerivAt edge₁ (edge₂ r) r := by
  have h := hasDerivAt_id' r
  apply (((((h.const_sub 2).mul ((power_d r).mul_const (Real.log 4))).sub
    ((power_d r).sub_const 1)).sub ((((h.const_mul 4).const_sub 1).const_mul 2).mul_const
      (Real.log 4))).sub (h.const_mul 12)).congr_deriv
  unfold edge₂
  ring

theorem edge_third (r : ℝ) : HasDerivAt edge₂ (edge₃ r) r := by
  have h := hasDerivAt_id' r
  apply (((((h.const_sub 2).mul ((power_d r).mul_const ((Real.log 4)^2))).sub
    (((power_d r).mul_const (Real.log 4)).const_mul 2)).add_const (8*Real.log 4)).sub_const
      12).congr_deriv
  unfold edge₃
  ring

theorem edge_sign {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) : 0 < edge r := by
  have hL := Real.log_pos (by norm_num : (1:ℝ)<4)
  refine hermite (fun t _ => edge_first t) (fun t _ => edge_second t)
    (fun t _ => edge_third t) (fun t ht => ?_) ?_ ?_ ?_ hr
  · unfold edge₃
    have h : (2-t)*Real.log 4 < 3 := by nlinarith [ht.1,log_four]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sq_pos_of_pos hL))
  · simp [edge]
  · simp [edge₁]
  have h : (4:ℝ)^((1:ℝ)/2) = 2 := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [edge,h]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.power_d
#print axioms Kasumi.Impact.Echo.edge_first
#print axioms Kasumi.Impact.Echo.edge_second
#print axioms Kasumi.Impact.Echo.edge_third
#print axioms Kasumi.Impact.Echo.edge_sign
