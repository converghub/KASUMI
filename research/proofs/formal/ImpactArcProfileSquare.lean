import ImpactArcProfileShape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Completing the square gives a positive quadratic with a global inverse
primitive. No split in the sign of the prescribed curl is necessary. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (x : ℝ)

def num := den p x - p.s*x
def scale := Real.sqrt (4*K p ^ 2 - p.s^2)
def zeta := (2*K p ^ 2 * x - p.s)/scale p
def factor (p : Shape) := p.s / (2*K p ^ 2)

theorem ratio : branch p x = num p x / den p x := by
  rw [branch,num,sub_div,div_self (den_pos p x).ne']

theorem num_pos : 0 < num p x :=
  (mul_pos (branch_pos p x) (den_pos p x)).trans_eq
    ((eq_div_iff (den_pos p x).ne').mp (ratio p x))

theorem scale_pos : 0 < scale p := Real.sqrt_pos.mpr (discriminant p)

theorem scale_sq : scale p ^ 2 = 4*K p ^ 2 - p.s^2 :=
  Real.sq_sqrt (discriminant p).le

theorem complete :
    1 + zeta p x ^ 2 = 4*K p^2 * num p x / scale p ^ 2 := by
  have hd := sq_pos_of_pos (scale_pos p)
  rw [zeta,div_pow,eq_div_iff hd.ne',add_mul,div_mul_cancel₀ _ hd.ne',scale_sq,num,den]
  ring

theorem den_derivative : HasDerivAt (den p) (2*K p^2*x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_mul (K p^2)).const_add 1
  apply h.congr_deriv
  norm_num
  ring

theorem num_derivative : HasDerivAt (num p) (2*K p^2*x - p.s) x := by
  have hd : HasDerivAt (fun y : ℝ => p.s*y) p.s x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul p.s
  exact (den_derivative p x).sub hd

theorem zeta_derivative : HasDerivAt (zeta p) (2*K p ^ 2 / scale p) x := by
  simpa only [mul_one,zeta] using
    (((hasDerivAt_id' x).const_mul (2*K p^2)).sub_const p.s).div_const (scale p)

theorem arctan_derivative :
    HasDerivAt (fun y => Real.arctan (zeta p y)) (scale p / (2 * num p x)) x := by
  refine (zeta_derivative p x).arctan.congr_deriv ?_
  rw [complete]
  have hs := scale_pos p
  have hk := K_pos p
  have hn := num_pos p x
  field_simp
  ring

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.ratio
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.num_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.scale_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.scale_sq
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.complete
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.den_derivative
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.num_derivative
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.zeta_derivative
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.arctan_derivative
