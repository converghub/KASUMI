import ImpactArcProfileExtrema
import ImpactArcProfileMeans

/-! Both phase integrals have a positive safety margin. This is a bound on the
true target. An implementation still has to pass its outward endpoint test. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) {R : ℝ}

theorem root_range : mean root ∈ Icc 0 (1/9:ℝ) := by
  have hh := root_bounds 0
  norm_num [moments,tail] at hh ⊢
  exact hh

theorem lower_measurable (hR : 0 < R) :
    MeasurableSet (lower R) := (strip_measurable R).inter (under_measurable hR)

theorem above_measurable (hR : 0 < R) :
    MeasurableSet (above R) := (strip_measurable R).diff (under_measurable hR)

theorem weighted_floor {U : Set (ℝ × ℝ)} (hm : MeasurableSet U) (hu : U ⊆ strip R) :
    (1-amplitude p)*reading U (fun _ => 1) ≤ reading U (sound p) := by
  rw [reading,reading,←integral_const_mul]
  apply setIntegral_mono_on _ _ hm
  · intro x _
    rw [mul_one]
    exact (branch_lower p _).2
  · exact (strip_integrable (f := fun _ => 1) continuous_const).mono_set hu |>.const_mul _
  · exact (strip_integrable (smooth p).continuous).mono_set hu

theorem area_bounds (hR : 0 < R) :
    R ≤ reading (lower R) (fun _ => 1) ∧
    R + 8/9*R^2 ≤ reading (above R) (fun _ => 1) := by
  rw [partition hR continuous_const,area hR,lower_area hR,lowerArea]
  obtain ⟨h₁,h₂⟩ := root_range
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg R) h₁]
  · nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg R)]

theorem phase_bounds (hR : 0 < R) :
    R/2 < reading (lower R) (sound p) ∧ R/2 < reading (above R) (sound p) := by
  obtain ⟨hl,hr⟩ := area_bounds hR
  have he : R/2 < (1-amplitude p)*R := by
    nlinarith only [mul_lt_mul_of_pos_right (show amplitude p < 1/2 by
      linarith [amplitude_le p,p.small]) hR]
  have hp := (minimum p).1.le
  exact ⟨he.trans_le ((mul_le_mul_of_nonneg_left hl hp).trans
    (weighted_floor p (lower_measurable hR) inter_subset_left)),
    he.trans_le ((mul_le_mul_of_nonneg_left (show R ≤ reading (above R) (fun _ => 1)
      by nlinarith [sq_nonneg R]) hp).trans
    (weighted_floor p (above_measurable hR) diff_subset))⟩

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.root_range
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.lower_measurable
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.above_measurable
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.weighted_floor
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.area_bounds
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.phase_bounds
