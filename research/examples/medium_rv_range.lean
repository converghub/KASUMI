import medium_rv_base

/-! The normalized integrand splits into a polynomial and a nonnegative
remainder. Only the remainder changes with the parameter. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open MeasureTheory Set Filter
open scoped Topology

variable {c u : ℝ}

theorem normalized_kernel (hc : 0 ≤ c) (u r : ℝ) :
    (1+c*u^2)*kernel c u r =
      (r^2-u^2)*u^2 + (r^2-u^2)^2/(1+c*r^2) := by
  have hn : 1+c*r^2 ≠ 0 := by positivity
  unfold kernel
  field_simp
  ring

theorem normalized_strictAntiOn (hu : 0 < u) :
    StrictAntiOn (fun c => normalized c u) (Ici 0) := by
  intro c hc d hd hcd
  change 0 ≤ c at hc
  change 0 ≤ d at hd
  dsimp only [normalized, moment]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith) (continuous_const.mul (kernel_continuous hd u)).continuousOn
    (continuous_const.mul (kernel_continuous hc u)).continuousOn ?_
    ⟨u/2, ⟨by linarith, by linarith⟩, ?_⟩
  · intro r _
    rw [normalized_kernel hd, normalized_kernel hc]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcd.le (sq_nonneg _))))
  · rw [normalized_kernel hd, normalized_kernel hc]
    have hn : (u/2)^2-u^2 ≠ 0 := ne_of_lt (by nlinarith [sq_pos_of_pos hu])
    refine add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_left (sq_pos_of_ne_zero hn)
      (by positivity) (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right hcd (by positivity))))

theorem normalized_convergence (hu : 0 < u) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : ∀ᶠ c in l, 0 ≤ c) (f : ℝ → ℝ)
    (hf : ∀ r : ℝ, r ≠ 0 → Tendsto (fun c => (1+c*u^2)*kernel c u r) l (𝓝 (f r))) :
    Tendsto (fun c => normalized c u) l (𝓝 (∫ r in (-1:ℝ)..u, f r)) := by
  simp only [normalized, moment, ← intervalIntegral.integral_const_mul]
  have hb : Continuous (fun r : ℝ => |(r^2-u^2)*u^2| + (r^2-u^2)^2) := by fun_prop
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence _
    (hl.mono fun c hc => (continuous_const.mul (kernel_continuous hc u)).aestronglyMeasurable)
    ?_ (hb.continuousOn.intervalIntegrable_of_Icc (by linarith)) ?_
  · refine hl.mono fun c hc => Eventually.of_forall fun r _ => ?_
    rw [Real.norm_eq_abs, normalized_kernel hc]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (by positivity : 0 ≤ (r^2-u^2)^2/(1+c*r^2))]
    exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
  · have hn : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by simp [ae_iff]
    exact hn.mono fun r hr _ => hf r hr

theorem normalized_continuousOn (hu : 0 < u) :
    ContinuousOn (fun c => normalized c u) (Ici 0) := by
  intro c hc
  change 0 ≤ c at hc
  unfold ContinuousWithinAt
  dsimp only
  conv_rhs => rw [normalized, moment, ← intervalIntegral.integral_const_mul]
  refine normalized_convergence hu self_mem_nhdsWithin _ fun r _ => ?_
  have hn : 1+c*r^2 ≠ 0 := by positivity
  apply ContinuousAt.continuousWithinAt
  unfold kernel
  fun_prop (disch := exact hn)

theorem normalized_zero (u : ℝ) : normalized 0 u = (3-5*u^2-2*u^5)/15 := by
  have hd (r : ℝ) (_ : r ∈ uIcc (-1) u) :
      HasDerivAt (fun x => x^5/5-u^2*x^3/3) (kernel 0 u r) r := by
    refine (((hasDerivAt_pow 5 r).div_const 5).sub
      (((hasDerivAt_pow 3 r).const_mul (u^2)).div_const 3)).congr_deriv ?_
    norm_num [kernel]
    ring
  rw [normalized, moment, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((kernel_continuous le_rfl u).intervalIntegrable _ _)]
  ring

theorem normalized_tendsto (hu : 0 < u) :
    Tendsto (fun c => normalized c u) atTop (𝓝 (u^2*(1-3*u^2-2*u^3)/3)) := by
  have hd (r : ℝ) (_ : r ∈ uIcc (-1) u) :
      HasDerivAt (fun x => (x^3/3-u^2*x)*u^2) ((r^2-u^2)*u^2) r := by
    refine ((((hasDerivAt_pow 3 r).div_const 3).sub
      ((hasDerivAt_id' r).const_mul (u^2))).mul_const (u^2)).congr_deriv ?_
    norm_num
  have hp : Continuous (fun r : ℝ => (r^2-u^2)*u^2) := by fun_prop
  have he : (∫ r in (-1:ℝ)..u, (r^2-u^2)*u^2) = u^2*(1-3*u^2-2*u^3)/3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hp.intervalIntegrable _ _)]
    ring
  rw [← he]
  refine normalized_convergence hu (eventually_ge_atTop 0) _ fun r hr => ?_
  have ht : Tendsto (fun c : ℝ => 1+c*r^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_id.atTop_mul_const (sq_pos_of_ne_zero hr))
  have hq : Tendsto (fun c : ℝ => (r^2-u^2)^2/(1+c*r^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h := hq.const_add ((r^2-u^2)*u^2)
  rw [add_zero] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun _ hc => (normalized_kernel hc u r).symm)

theorem normalized_eq_zero_iff (hc : 0 ≤ c) (u : ℝ) :
    normalized c u = 0 ↔ moment c u = 0 := by
  have hn : 1+c*u^2 ≠ 0 := by positivity
  simp [normalized, hn]

theorem moment_zero_range (hc : 0 < c) (hu : 0 < u) (hz : moment c u = 0) :
    1/2 < u ∧ 0 < 3-5*u^2-2*u^5 := by
  have hz' := (normalized_eq_zero_iff hc.le u).mpr hz
  have hm := normalized_strictAntiOn hu
  have h0 : normalized c u < normalized 0 u := hm (mem_Ici.mpr le_rfl) hc.le hc
  rw [hz', normalized_zero] at h0
  have h1 : normalized (c+1) u < normalized c u :=
    hm (show c ∈ Ici 0 from hc.le) (show c+1 ∈ Ici 0 from by change 0 ≤ c+1; linarith)
      (by linarith)
  rw [hz'] at h1
  have h2 : u^2*(1-3*u^2-2*u^3)/3 ≤ normalized (c+1) u := by
    apply le_of_tendsto (normalized_tendsto hu)
    filter_upwards [eventually_gt_atTop (c+1)] with d hd
    have hb : 0 ≤ c+1 := by linarith
    exact (hm hb (hb.trans hd.le) hd).le
  refine ⟨?_, by linarith only [h0]⟩
  by_contra! hv
  have h3 : 0 ≤ u^2*(1-3*u^2-2*u^3)/3 := by
    rw [show 1-3*u^2-2*u^3 = (1-2*u)*(1+u)^2 by ring]
    have : 0 ≤ 1-2*u := by linarith
    positivity
  exact not_lt_of_ge (h3.trans h2) h1

theorem existsUnique_moment_zero (hl : 1/2 < u) (hr : 0 < 3-5*u^2-2*u^5) :
    ∃! c : ℝ, 0 < c ∧ moment c u = 0 := by
  have hu : 0 < u := by linarith
  have h0 : 0 < normalized 0 u := by rw [normalized_zero]; positivity
  have hn : u^2*(1-3*u^2-2*u^3)/3 < 0 := by
    rw [show 1-3*u^2-2*u^3 = -((2*u-1)*(1+u)^2) by ring, mul_neg, neg_div]
    have : 0 < 2*u-1 := by linarith
    exact neg_neg_of_pos (by positivity)
  obtain ⟨d,hd,hd'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((normalized_tendsto hu).eventually (gt_mem_nhds hn))).exists
  have hcont := (normalized_continuousOn hu).mono (Icc_subset_Ici_self (b := d))
  obtain ⟨c,hc,hz⟩ := intermediate_value_Icc' hd.le hcont
    (show (0:ℝ) ∈ Icc _ _ from ⟨hd'.le, h0.le⟩)
  change normalized c u = 0 at hz
  have hp := hc.1.lt_of_ne (by intro e; rw [← e] at hz; exact h0.ne' hz)
  refine ⟨c, ⟨hp, (normalized_eq_zero_iff hp.le u).mp hz⟩, ?_⟩
  rintro b ⟨hb, hz'⟩
  exact (normalized_strictAntiOn hu).injOn hb.le hp.le
    (((normalized_eq_zero_iff hb.le u).mpr hz').trans hz.symm)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.normalized_kernel
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.normalized_strictAntiOn
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.normalized_convergence
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.normalized_continuousOn
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.normalized_zero
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.normalized_tendsto
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.normalized_eq_zero_iff
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.moment_zero_range
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.existsUnique_moment_zero
