import ImpactArcProfileVortex

/-! The global sound-speed minimum and the reverse vorticity peak are attained.
Their domains are all transverse positions, not a restricted observation strip. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape)

theorem reflection (x : ℝ) : branch p (-x) + branch p x = 2 := by
  rw [branch,branch,den,den,neg_sq,mul_neg,neg_div]
  ring

theorem ends :
    ∃ y z, sound p y = 1-amplitude p ∧ sound p z = 1+amplitude p := by
  let t := (K p)⁻¹
  have h : |branch p t - 1| = amplitude p := sharp p
  have ht := reflection p t
  rcases le_total 0 (branch p t - 1) with hp|hn
  · rw [abs_of_nonneg hp] at h
    refine ⟨-t-1/2,t-1/2,?_,?_⟩ <;> rw [sound,sub_add_cancel] <;> linarith
  · rw [abs_of_nonpos hn] at h
    refine ⟨t-1/2,-t-1/2,?_,?_⟩ <;> rw [sound,sub_add_cancel] <;> linarith

theorem speed_range :
    range (sound p) = Icc (1-amplitude p) (1+amplitude p) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    obtain ⟨ha,hb⟩ := abs_le.mp (full_bound p (x+1/2))
    rw [sound]
    exact ⟨by linarith,by linarith⟩
  · obtain ⟨x,y,hx,hy⟩ := ends p
    rw [←hx,←hy]
    exact intermediate_value_univ x y (smooth p).continuous

theorem minimum :
    0 < 1-amplitude p ∧ IsLeast (range (sound p)) (1-amplitude p) := by
  obtain ⟨x,_,hx,_⟩ := ends p
  refine ⟨(branch_lower p x).1,⟨x,hx⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (branch_lower p (t+1/2)).2

theorem reverse_bound (x : ℝ) : -1/8 ≤ shapeFactor p x := by
  rw [shapeFactor,le_div_iff₀ (sq_pos_of_pos (den_pos p _)),den]
  nlinarith only [sq_nonneg (K p^2*(x+1/2)^2-3)]

theorem reverse_peak :
    shapeFactor p (Real.sqrt 3 / K p - 1/2) = -1/8 := by
  rw [shapeFactor,den,sub_add_cancel,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    mul_div_cancel₀ _ (sq_pos_of_pos (K_pos p)).ne']
  norm_num

theorem curl_factor_range : range (shapeFactor p) = Icc (-1/8) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t,rfl⟩
    exact ⟨reverse_bound p t, (abs_le.mp (peak_bound p t)).2⟩
  · have hx : shapeFactor p (-1/2) = 1 := by norm_num [shapeFactor,den]
    have hf : Continuous (shapeFactor p) := by
      unfold shapeFactor den
      fun_prop (disch := intro x; positivity)
    simpa only [reverse_peak,hx] using intermediate_value_univ
      (Real.sqrt 3 / K p - 1/2) (-1/2) hf

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reflection
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.ends
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.speed_range
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.minimum
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reverse_bound
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.reverse_peak
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.curl_factor_range
