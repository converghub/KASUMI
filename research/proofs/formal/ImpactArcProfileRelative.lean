import ImpactArcProfileMargins
import ImpactArcProfileBits
import ImpactArcProfileInverse

/-! A single depth policy controls all four non-polynomial section targets in
relative error, independent of all physical parameters. This is a theorem
about truncation, before any endpoint rounding or finite resource caps. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def Relative (b : ℕ) (target estimate : ℝ) :=
  0 < target ∧ |target - estimate| ≤ target / 2^b

variable (p : Shape) (R : ℝ) (n : ℕ)

def gasEstimate :=
  R*(2+R) + R*factor p*(Real.log (den p (left R)) - Real.log (den p (1/2))) -
    lowerEstimate p R n

def areaEstimate := R*(1+R*moments h n)

variable {R} (hR : 0 < R)
include hR

theorem gas_error :
    |reading (above R) (sound p) - gasEstimate p R n| ≤ R*(R+1)*tail n := by
  rw [partition hR (smooth p).continuous,gasEstimate,full_weight p hR,
    sub_sub_sub_cancel_left,abs_sub_comm]
  exact uniform_lower p hR n

theorem area_error :
    |reading (lower R) (fun _ => 1) - areaEstimate R n| ≤ R*(R+1)*tail n := by
  have hh := root_bounds n
  have h₁ : 0 ≤ mean root - moments h n := sub_nonneg.mpr hh.1
  have h₂ : mean root - moments h n ≤ tail n := sub_le_iff_le_add'.mpr hh.2
  rw [lower_area hR,lowerArea,areaEstimate,←mul_sub,add_sub_add_left_eq_sub,←mul_sub,
    ←mul_assoc,abs_of_nonneg (mul_nonneg (by positivity) h₁)]
  exact mul_le_mul (by nlinarith) h₂ h₁ (by positivity)

theorem relative_from_margin {b : ℕ} (hb : 30 ≤ b) {q x : ℝ}
    (hq : R*(R+1)/48 ≤ q) (he : |q-x| ≤ R*(R+1)*tail (b/2)) : Relative b q x := by
  refine ⟨lt_of_lt_of_le (by positivity) hq,he.trans ?_⟩
  calc
    _ ≤ R*(R+1)*(1/(48*2^b)) :=
      mul_le_mul_of_nonneg_left (mean_relative_bits b hb) (by positivity)
    _ = R*(R+1)/48/2^b := by rw [div_div,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right hq (by positivity)

theorem relative_accuracy {b : ℕ} (hb : 30 ≤ b) :
    Relative b (reading (lower R) (fun _ => 1)) (areaEstimate R (b/2)) ∧
    Relative b (reading (lower R) (sound p)) (lowerEstimate p R (b/2)) ∧
    Relative b (reading (above R) (sound p)) (gasEstimate p R (b/2)) ∧
    Relative b (reading (strip R) (fun y => (sound p y)⁻¹))
      (inverseEstimate p R (b/4+2)) := by
  obtain ⟨hl,hg⟩ := margins p hR
  have hi := inverse_floor p hR
  refine ⟨relative_from_margin hR hb ?_ (area_error _ hR),
    relative_from_margin hR hb hl (uniform_lower p hR _),
    relative_from_margin hR hb hg (gas_error p _ hR),
    hR.trans_le hi,(uniform_inverse p _ hR).trans ?_⟩
  · rw [lower_area hR,lowerArea]
    nlinarith only [hR,mul_le_mul_of_nonneg_left root_large (sq_nonneg R),sq_nonneg R]
  · rw [←mul_one_div]
    exact mul_le_mul hi (atan_bits b) (by unfold atanRadius; positivity) (hR.le.trans hi)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.gas_error
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.area_error
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.relative_from_margin
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.relative_accuracy
