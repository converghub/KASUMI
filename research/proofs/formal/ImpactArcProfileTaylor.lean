import ImpactArcProfilePrimitive

/-! A finite arctangent polynomial and its exact remainder, via integration of
the finite geometric identity. There is no convergence condition on x. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def power (n : ℕ) (x : ℝ) := x * (-(x^2))^n

def atanTerm (n : ℕ) (x : ℝ) := power n x / (2*n+1:ℝ)

def atanPoly (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, atanTerm i x

def atanResidue (n : ℕ) (x : ℝ) := (-(x^2))^n / (1+x^2)

variable (n : ℕ) (x : ℝ)

theorem power_start : power 0 x = x := by simp [power]

theorem power_step : power (n+1) x = -(power n x) * x^2 := by
  rw [power,power,pow_succ]
  ring

theorem power_norm : |power n x| = |x|^ (2*n+1) := by
  rw [power,abs_mul,abs_pow,abs_neg,abs_pow,pow_succ _ (2*n),pow_mul,mul_comm]

theorem atan_odd : atanPoly n (-x) = -atanPoly n x := by
  simp [atanPoly,atanTerm,power,neg_sq,neg_div,Finset.sum_neg_distrib]

theorem term_deriv : HasDerivAt (atanTerm n) ((-(x^2))^n) x := by
  have he : atanTerm n = fun t => (-1:ℝ)^n * t^(2*n+1) / (2*n+1:ℝ) := by
    funext t
    rw [atanTerm,power,pow_succ _ (2*n),pow_mul,←mul_assoc,←mul_pow,neg_one_mul,mul_comm]
  rw [he]
  apply ((((hasDerivAt_id' x).pow (2*n+1)).const_mul ((-1:ℝ)^n)).div_const _).congr_deriv
  rw [Nat.add_sub_cancel,mul_one,pow_mul]
  push_cast
  rw [show (-(x^2))^n = (-1:ℝ)^n * (x^2)^n by rw [←mul_pow,neg_one_mul]]
  field_simp
  ring

theorem residue_deriv :
    HasDerivAt (fun t => Real.arctan t - atanPoly n t) (atanResidue n x) x := by
  have hq : HasDerivAt (atanPoly n) (∑ j ∈ Finset.range n, (-(x^2))^j) x :=
    HasDerivAt.sum (A := atanTerm) (fun j _ => term_deriv j x)
  apply ((Real.hasDerivAt_arctan x).sub hq).congr_deriv
  have hh : -(x^2) ≠ 1 := by nlinarith
  rw [geom_sum_eq hh,atanResidue,show -(x^2)-1 = -(1+x^2) by ring,div_neg]
  have hn : 0 < 1+x^2 := by positivity
  field_simp

theorem residue_cont : Continuous (atanResidue n) :=
  ((continuous_id.pow 2).neg.pow _).div (continuous_const.add (continuous_id.pow 2))
    fun _ => by positivity

theorem residue_integral :
    Real.arctan x - atanPoly n x = ∫ t in (0:ℝ)..x, atanResidue n t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => residue_deriv n t)
    ((residue_cont n).intervalIntegrable _ _)]
  simp [Real.arctan_zero,atanPoly,atanTerm,power]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.power_start
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.power_step
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.power_norm
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.atan_odd
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.term_deriv
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.residue_deriv
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.residue_cont
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.residue_integral
