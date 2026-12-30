import ImpactArcProfileRemainder

/-! Exact real arithmetic before the integer recurrences are rounded. For every
finite truncation, the same tail suffices for both transverse means. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

theorem root_bounds (n : ℕ) :
    mean root ∈ Icc (moments h n) (moments h n + tail n) :=
  remainder h_bounds n (fun _ hv => root_series hv)
    ((root_cont.comp (continuous_id.pow 2)).intervalIntegrable _ _)

theorem kernel_bounds (p : Shape) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    let q := coeff (alpha p R) (beta p R)
    mean (kernel (alpha p R) (beta p R)) ∈
      Icc (moments (logCoeff q) n) (moments (logCoeff q) n + tail n) :=
  remainder (log_unit _ (coeff_admissible p hR)) n
    (fun _ hv => kernel_series hv (coeff_admissible p hR)) (kernel_able p hR)

def lowerEstimate (p : Shape) (R : ℝ) (n : ℕ) :=
  R*(1+R*moments h n) + R*factor p *
    (Real.log (den p (left R)) - Real.log (base p R) +
      moments (logCoeff (coeff (alpha p R) (beta p R))) n)

theorem lower_error (p : Shape) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    |reading (lower R) (sound p) - lowerEstimate p R n| ≤
      R * (R + |factor p|) * tail n := by
  have hr := root_bounds n
  have hk := kernel_bounds p hR n
  let U := mean root - moments h n
  let V := mean (kernel (alpha p R) (beta p R)) -
    moments (logCoeff (coeff (alpha p R) (beta p R))) n
  have hu : U ∈ Icc (0:ℝ) (tail n) :=
    ⟨sub_nonneg.mpr hr.1,sub_le_iff_le_add'.mpr hr.2⟩
  have hv : V ∈ Icc (0:ℝ) (tail n) :=
    ⟨sub_nonneg.mpr hk.1,sub_le_iff_le_add'.mpr hk.2⟩
  have he : reading (lower R) (sound p) - lowerEstimate p R n = R*(R*U + factor p*V) := by
    rw [lower_weight p hR,lowerWeight,lowerArea,lowerEstimate]
    unfold U V
    ring
  rw [he,abs_mul,abs_of_pos hR,mul_assoc R (R+_)]
  apply mul_le_mul_of_nonneg_left _ hR.le
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hR,abs_of_nonneg hu.1,abs_of_nonneg hv.1,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu.2 hR.le)
    (mul_le_mul_of_nonneg_left hv.2 (abs_nonneg _))

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.root_bounds
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.kernel_bounds
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.lower_error
