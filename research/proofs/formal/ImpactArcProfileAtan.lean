import ImpactArcProfileTaylor
import ImpactArcProfileAngle

/-! A two-sided arctangent enclosure valid even when a rounded argument
straddles zero. Only the argument of the exact function is reduced. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (n : ℕ) (x : ℝ)

theorem residue_bound : ‖atanResidue n x‖ ≤ x^(2*n) := by
  rw [atanResidue,norm_div,norm_pow,norm_neg,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+x^2),pow_mul]
  exact div_le_self (by positivity) (by nlinarith)

theorem even_integral : (∫ t in (0:ℝ)..x, t^(2*n)) = x^(2*n+1)/(2*n+1:ℝ) := by
  have hd (u : ℝ) : HasDerivAt (fun t => t^(2*n+1)/(2*n+1:ℝ)) (u^(2*n)) u := by
    apply (((hasDerivAt_id' u).pow (2*n+1)).div_const _).congr_deriv
    rw [Nat.add_sub_cancel,mul_one]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((continuous_id.pow _).intervalIntegrable _ _)]
  simp

theorem atan_nonneg_bound (hx : 0 ≤ x) :
    |Real.arctan x - atanPoly n x| ≤ |power n x|/(2*n+1:ℝ) := by
  rw [residue_integral,power_norm,abs_of_nonneg hx,←even_integral,←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hx).trans ?_
  exact intervalIntegral.integral_mono_on hx ((residue_cont n).norm.intervalIntegrable _ _)
    ((continuous_id.pow _).intervalIntegrable _ _) fun u _ => residue_bound n u

theorem atan_bound : |Real.arctan x - atanPoly n x| ≤ |power n x|/(2*n+1:ℝ) := by
  rcases le_total 0 x with hx|hx
  · exact atan_nonneg_bound n x hx
  · have h := atan_nonneg_bound n (-x) (neg_nonneg.mpr hx)
    rw [Real.arctan_neg,atan_odd,neg_sub_neg,abs_sub_comm,power_norm,abs_neg] at h
    rw [power_norm]
    exact h

def atanEstimate : ℝ := 8 * atanPoly n (reduced x)

def atanRadius : ℝ := 8 * ((1/5:ℝ)^(2*n+1)/(2*n+1:ℝ))

theorem atan_reduced : |Real.arctan x - atanEstimate n x| ≤ atanRadius n := by
  rw [reduced_atan,atanEstimate,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8),atanRadius]
  refine mul_le_mul_of_nonneg_left ((atan_bound n _).trans ?_) (by norm_num)
  rw [power_norm]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (reduced_small x).le _) (by positivity)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.residue_bound
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.even_integral
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atan_nonneg_bound
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atan_bound
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atan_reduced
