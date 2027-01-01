import echo_place

/-! A spatially uniform error estimate even across the moving front. The
extension of the displacement is decreasing and vanishes at the front,
so taking its positive part recovers the actual displacement. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory Kasumi.Bath

theorem travel_anti (a : Signal) (t : ℝ) : Antitone (travel a t) := by
  intro x y h
  have hn : (0:ℝ) ≤ 2 := by norm_num
  have hu := (primitive_increment a (sub_le_sub (le_refl t) h)).1
  have hf : foot a 2 (t+x) ≤ foot a 2 (t+y) := (clock_strict a hn).le_iff_le.mp (by
    rw [clock_foot a hn,clock_foot a hn]
    exact add_le_add le_rfl h)
  have hx := clock_foot a hn (t+x)
  have hy := clock_foot a hn (t+y)
  unfold clock at hx hy
  unfold travel back offset
  linarith only [hu,hf,hx,hy,max_le_max (le_refl (0:ℝ)) h,h]

theorem move_positive_part (a : Signal) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    move a t x = max 0 (travel a t x) := by
  unfold move
  rcases le_total x (front a t) with h|h
  · rw [min_eq_left h,max_eq_right ((travel_front a ht).symm.le.trans (travel_anti a t h))]
  · rw [min_eq_right h,travel_front a ht,
      max_eq_left ((travel_anti a t h).trans (travel_front a ht).le)]

theorem sheet_error (d : Program) (w z : History) {s t : ℝ} (hs : s ≤ t) :
    |sheetIntegral d w s - sheetIntegral d z s| ≤ d.gain * dist w z * t^2 / 2 := by
  have hg := d.enabled.1
  rcases le_total s 0 with ha|ha
  · rw [sheet_zero d w ha,sheet_zero d z ha,sub_self,abs_zero]
    positivity
  let f := fun x : ℝ => d.gain * dist w z * x
  have hf : Continuous f := by unfold f; fun_prop
  have hh (x : ℝ) (hx : x ∈ Icc 0 s) : |boost d w x - boost d z x| ≤ f x := by
    have hc : clip x ≤ x := max_le hx.1 (min_le_right _ _)
    have he : |trial w x - trial z x| ≤ dist w z :=
      (clip_error 0 (w (clipAt x)) (z (clipAt x))).trans
        (by rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _)
    rw [boost,boost,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hg (clipped x).1)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hc hg) he (abs_nonneg _)
      (mul_nonneg hg hx.1)).trans (by unfold f; exact le_of_eq (by ring))
  have hi : (∫ x in (0:ℝ)..s, f x) = d.gain * dist w z * s^2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => d.gain * dist w z * x^2 / 2) _ (hf.intervalIntegrable _ _)]
    · norm_num
    intro x _
    apply ((((hasDerivAt_id' x).pow 2).const_mul (d.gain * dist w z)).div_const 2).congr_deriv
    unfold f
    ring
  have hw := (boost_cont d w).intervalIntegrable 0 s (μ := volume)
  have hz := (boost_cont d z).intervalIntegrable 0 s (μ := volume)
  rw [sheetIntegral,sheetIntegral,← intervalIntegral.integral_sub hw hz]
  apply (intervalIntegral.abs_integral_le_integral_abs ha).trans
  refine (intervalIntegral.integral_mono_on ha (hw.sub hz).abs (hf.intervalIntegrable _ _) hh).trans ?_
  rw [hi]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hs 2) (by positivity)) (by norm_num)

theorem back_error (d : Program) (w z : History) {s t : ℝ} (ht : 0 ≤ t) (hs : s ≤ t+1) :
    |back (signal d w) s - back (signal d z) s| ≤ d.gain * dist w z * t^2 / 250 := by
  let a := signal d w
  let b := signal d z
  have hn : (0:ℝ) ≤ 2 := by norm_num
  have hm : foot b 2 s - lag ≤ t/5 := by
    have hu : 0 ≤ (t+1)/5 := by positivity
    have hh := clock_growth b hn hu
    rw [clock_zero] at hh
    have hp : foot b 2 s ≤ (t+1)/5 := (clock_strict b hn).le_iff_le.mp (by
      rw [clock_foot b hn]
      linarith only [hh,hs])
    unfold lag
    linarith only [hp]
  have he := sheet_error d w z hm
  have hx := clock_foot a hn s
  have hy := clock_foot b hn s
  have hu := clock_lower a hn (foot a 2 s) (foot b 2 s)
  have hv : clock a 2 (foot a 2 s) - clock a 2 (foot b 2 s) =
      -(2 * (sheetIntegral d w (foot b 2 s-lag) - sheetIntegral d z (foot b 2 s-lag))) := by
    rw [hx]
    have heq : clock a 2 (foot b 2 s) - clock b 2 (foot b 2 s) =
        2 * (sheetIntegral d w (foot b 2 s-lag) - sheetIntegral d z (foot b 2 s-lag)) := by
      simp only [a,b,clock,sheet_primitive]
      ring
    rw [hy] at heq
    linarith only [heq]
  rw [hv,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  have hr : foot a 2 s - foot b 2 s = -(2 * (back a s - back b s)) := by
    unfold clock at hx hy
    unfold back
    linarith only [hx,hy]
  rw [hr,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  change |back a s - back b s| ≤ _
  linarith only [he,hu]

theorem travel_error (d : Program) (w z : History) {t x : ℝ} (ht : t ∈ slab)
    (hx : x ∈ Icc (-lag) 1) :
    |travel (signal d w) t x - travel (signal d z) t x| ≤ d.gain * dist w z * t^2 / 32 := by
  rw [travel,travel,sub_sub_sub_cancel_right,← mul_sub,add_sub_add_comm,
    sheet_primitive,sheet_primitive,add_sub_add_left_eq_sub,abs_mul,
    abs_of_pos (show 0 < offset/2 by norm_num [offset])]
  rcases le_total x 0 with ha|ha
  · have hs : t+x ≤ 1 := by linarith only [ht.2,ha]
    rw [back_prefix d w hs,back_prefix d z hs,sub_self,add_zero,offset]
    have he := sheet_error d w z (show t-x-lag ≤ t by linarith only [hx.1])
    linarith only [he]
  have hs : t-x-lag ≤ 4*t/5 := by unfold lag; linarith only [ht.2,ha]
  have he := (abs_add_le _ _).trans (add_le_add (sheet_error d w z hs)
    (back_error d w z ht.1 (add_le_add le_rfl hx.2)))
  unfold offset
  have hg := d.enabled.1
  have hm : 0 ≤ d.gain * dist w z * t^2 := by positivity
  linarith only [he,hm]

/-- Uniform at a fixed material label, including when exactly one
of the two fronts has passed that label. -/
theorem motion_time_error (d : Program) (w z : History) {t x : ℝ}
    (ht : t ∈ slab) (hx : x ≤ 1) :
    |motion d w t x - motion d z t x| ≤ d.gain * dist w z * t^2 / 32 := by
  rcases le_total x (-lag) with h|h
  · rw [motion_left d w ht h,motion_left d z ht h,leftTravel,leftTravel,← mul_sub,
      add_sub_add_left_eq_sub,abs_mul,abs_of_pos (show 0 < offset/2 by norm_num [offset]),offset]
    have he := sheet_error d w z (show t+x+lag ≤ t by linarith only [h])
    linarith only [he]
  rw [motion,motion,if_neg (not_lt.mpr h),if_neg (not_lt.mpr h),
    move_positive_part _ ht.1,move_positive_part _ ht.1]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (travel_error d w z ht ⟨h,hx⟩))
  rw [sub_self,abs_zero]
  have hg := d.enabled.1
  positivity

theorem motion_error (d : Program) (w z : History) {t x : ℝ} (ht : t ∈ slab)
    (hx : x ∈ Icc (-1/2:ℝ) 1) :
    |motion d w t x - motion d z t x| ≤ dist w z / 32 := by
  refine (motion_time_error d w z ht hx.2).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  have hg := d.enabled.1
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2)).trans
    (mul_le_of_le_one_left dist_nonneg d.enabled.2)

end Kasumi.Echo
end
#print axioms Kasumi.Echo.travel_anti
#print axioms Kasumi.Echo.move_positive_part
#print axioms Kasumi.Echo.sheet_error
#print axioms Kasumi.Echo.back_error
#print axioms Kasumi.Echo.travel_error
#print axioms Kasumi.Echo.motion_time_error
#print axioms Kasumi.Echo.motion_error
