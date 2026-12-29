import ImpactArcProfileUniform

/-! Analytic error of replacing both endpoint arctangents with finite sums.
The factor 2 accounts for the two endpoints and the scale is at least one. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (R : ℝ) (n : ℕ)

def offset (x : ℝ) := Real.log (num p x) + 2*p.s/scale p * atanEstimate n (zeta p x)

def inverseEstimate := R*(2+R) + R*factor p*(offset p n (1/2)-offset p n (left R))

theorem offset_error (x : ℝ) :
    |factor p*(correction p x - offset p n x)| ≤ atanRadius n := by
  rw [correction,offset,add_sub_add_left_eq_sub,←mul_sub,←mul_assoc,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (attenuation p).le).trans (atan_reduced _ _)

theorem uniform_inverse {R : ℝ} (hR : 0 < R) :
    |reading (strip R) (fun y => (sound p y)⁻¹) - inverseEstimate p R n| ≤
      R*(2*atanRadius n) := by
  rw [full_inverse p hR,inverseEstimate,add_sub_add_left_eq_sub,←mul_sub,mul_assoc,
    show correction p (1/2)-correction p (left R)-(offset p n (1/2)-offset p n (left R)) =
      (correction p (1/2)-offset p n (1/2))-(correction p (left R)-offset p n (left R)) by ring,
    mul_sub (factor p),abs_mul,abs_of_pos hR,two_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (offset_error p n _) (offset_error p n _))) hR.le

theorem inverse_exact (hs : p.s = 0) :
    inverseEstimate p R n = R*(2+R) := by simp [inverseEstimate,factor,hs]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.offset_error
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.uniform_inverse
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.inverse_exact
