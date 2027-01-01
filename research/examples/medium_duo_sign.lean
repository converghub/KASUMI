import medium_duo_mass

/-! The mass-weighted mean shear profile lies strictly between the
extreme values attained on the reference cube. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled MeasureTheory

theorem interior_ratio : mass0 lake < mass1 lake ∧ mass1 lake < 2 * mass0 lake := by
  -- At this label the profile is 5/4, excluding equality at either endpoint.
  have hx : Benchmark.point (1/2) 0 ∈ lake.region :=
    Benchmark.label (by norm_num [abs_le]) (by norm_num)
  have strict {f g : Vec → ℝ} (hf : Continuous f) (hg : Continuous g)
      (hle : ∀ x ∈ lake.region, f x ≤ g x)
      (hne : f (Benchmark.point (1/2) 0) ≠ g (Benchmark.point (1/2) 0)) :
      ∫ x, f x ∂lake.mass < ∫ x, g x ∂lake.mass := by
    have hi := mass_integrable lake hf
    have hj := mass_integrable lake hg
    have ha : f ≤ᵐ[lake.mass] g := lake.mass_inside.mono hle
    refine lt_of_le_of_ne (integral_mono_ae hi hj ha) fun he => hne ?_
    exact lake.detect hf.continuousOn hg.continuousOn ((integral_eq_iff_of_ae_le hi hj ha).mp he) hx
  have hp : Continuous (fun x : Vec => profile (x 0)) :=
    profile_smooth.continuous.comp (continuous_apply 0)
  rw [mass0, mass1, ← integral_const_mul]
  constructor
  · exact strict continuous_const hp (fun x _ => le_add_of_nonneg_right (sq_nonneg (x 0)))
      (by norm_num [profile, Benchmark.point])
  · refine strict hp continuous_const ?_ (by norm_num [profile, Benchmark.point])
    intro x h
    change x ∈ Metric.closedBall (0 : Vec) 1 at h
    rw [Metric.mem_closedBall, dist_zero_right] at h
    have habs : |x 0| ≤ 1 := (norm_le_pi_norm x 0).trans h
    simpa only [profile, mul_one, one_add_one_eq_two] using
      add_le_add_left ((sq_le_one_iff_abs_le_one _).mpr habs) 1

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.interior_ratio
