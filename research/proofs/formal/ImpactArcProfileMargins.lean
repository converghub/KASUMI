import ImpactArcProfilePositive

/-! Uniform conditioning of the three positive targets. The first square-root
coefficient is enough to prevent the lower phase from becoming thin as R grows. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) {R : ℝ} (hR : 0 < R)

theorem root_large : 1/24 ≤ mean root := by
  have hh := (root_bounds 1).1
  norm_num [moments,weight,h] at hh
  exact hh

theorem min_x (x : ℝ) : 1/2 ≤ (sound p x)⁻¹ := by
  rw [one_div,inv_le_inv₀ (by norm_num) (sound_pos p _)]
  have hh := (abs_le.mp (full_bound p (x+1/2))).2
  rw [sound]
  linarith [amplitude_le p,p.small]

include hR

theorem inverse_floor :
    R ≤ reading (strip R) (fun y => (sound p y)⁻¹) := by
  have hf := (smooth p).continuous.inv₀ fun y => (sound_pos p y).ne'
  calc
    _ ≤ (1/2)*reading (strip R) (fun _ => 1) := by
      rw [area hR]
      nlinarith only [sq_nonneg R]
    _ ≤ _ := by
      rw [reading,reading,←integral_const_mul]
      apply setIntegral_mono_on _ (strip_integrable hf) (strip_measurable R)
      · intro x _
        rw [mul_one]
        exact min_x p _
      · exact (strip_integrable (f := fun _ => 1) continuous_const).const_mul _

theorem margins :
    R*(R+1)/48 ≤ reading (lower R) (sound p) ∧
    R*(R+1)/48 ≤ reading (above R) (sound p) := by
  have hh : 1/2 ≤ 1-amplitude p := by linarith [amplitude_le p,p.small]
  have hl : 0 ≤ reading (lower R) (fun _ => 1) := hR.le.trans (area_bounds hR).1
  have hg : 0 ≤ reading (above R) (fun _ => 1) := by
    nlinarith only [hR,(area_bounds hR).2,sq_nonneg R]
  constructor
  · apply le_trans _ (weighted_floor p (lower_measurable hR) inter_subset_left)
    apply le_trans _ (mul_le_mul_of_nonneg_right hh hl)
    rw [lower_area hR,lowerArea]
    nlinarith only [hR,mul_le_mul_of_nonneg_left root_large (sq_nonneg R)]
  · apply le_trans _ (weighted_floor p (above_measurable hR) diff_subset)
    apply le_trans _ (mul_le_mul_of_nonneg_right hh hg)
    nlinarith only [hR,(area_bounds hR).2,sq_nonneg R]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.root_large
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.min_x
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.inverse_floor
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.margins
