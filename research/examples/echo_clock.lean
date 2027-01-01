import echo_core

/-! The two travel maps have global inverses, even for incident traces
which are only continuous. The lower slope controls errors in retarded time. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory Kasumi.Bath

theorem primitive_deriv (w : Signal) (s : ℝ) :
    HasDerivAt (primitive w) (w.a s) s :=
  intervalIntegral.integral_hasDerivAt_right (w.cont.intervalIntegrable 0 s)
    w.cont.stronglyMeasurable.stronglyMeasurableAtFilter w.cont.continuousAt

theorem clock_deriv (w : Signal) (n s : ℝ) :
    HasDerivAt (clock w n) (1+n*w.a s) s :=
  (hasDerivAt_id' s).add ((primitive_deriv w s).const_mul n)

theorem clock_zero (w : Signal) (n : ℝ) : clock w n 0 = 0 := by
  simp [clock,primitive]

theorem clock_growth (w : Signal) {n s t : ℝ} (hn : 0 ≤ n) (h : s ≤ t) :
    (1+2*n)*(t-s) ≤ clock w n t-clock w n s := by
  have hi := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := (2:ℝ)))
    (w.cont.intervalIntegrable s t (μ := volume)) (fun a _ => (w.range a).1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have he := intervalIntegral.integral_add_adjacent_intervals
    (w.cont.intervalIntegrable 0 s (μ := volume)) (w.cont.intervalIntegrable s t)
  unfold clock primitive
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left hi hn]

theorem clock_strict (w : Signal) {n : ℝ} (hn : 0 ≤ n) : StrictMono (clock w n) := by
  intro s t h
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr h))
    (clock_growth w hn h.le))

theorem clock_lower (w : Signal) {n : ℝ} (hn : 0 ≤ n) (s t : ℝ) :
    (1+2*n)*|s-t| ≤ |clock w n s-clock w n t| := by
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr ((clock_strict w hn).monotone h))]
    exact clock_growth w hn h
  · rw [abs_sub_comm,abs_sub_comm (clock w n s),abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr ((clock_strict w hn).monotone h))]
    exact clock_growth w hn h

theorem clock_onto (w : Signal) {n : ℝ} (hn : 0 ≤ n) : Function.Surjective (clock w n) := by
  intro t
  have hc : Continuous (clock w n) := continuous_iff_continuousAt.mpr
    (fun s => (clock_deriv w n s).continuousAt)
  rcases le_total 0 t with h|h
  · have ha := clock_growth w hn h
    rw [clock_zero] at ha
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc h hc.continuousOn
      (show t ∈ Icc (clock w n 0) (clock w n t) by
        rw [clock_zero]
        exact ⟨h,by linarith only [ha,mul_nonneg hn h]⟩)
    exact ⟨x,hx⟩
  · have ha := clock_growth w hn h
    rw [clock_zero] at ha
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc h hc.continuousOn
      (show t ∈ Icc (clock w n t) (clock w n 0) by
        rw [clock_zero]
        exact ⟨by linarith only [ha,mul_nonpos_of_nonneg_of_nonpos hn h],h⟩)
    exact ⟨x,hx⟩

theorem clock_foot (w : Signal) {n : ℝ} (hn : 0 ≤ n) (t : ℝ) :
    clock w n (foot w n t) = t :=
  Function.rightInverse_invFun (clock_onto w hn) t

theorem foot_clock (w : Signal) {n : ℝ} (hn : 0 ≤ n) (s : ℝ) :
    foot w n (clock w n s) = s :=
  Function.leftInverse_invFun (clock_strict w hn).injective s

theorem foot_mem (w : Signal) {n t : ℝ} (hn : 0 ≤ n) (ht : t ∈ slab) :
    foot w n t ∈ Icc 0 t := by
  have h0 : 0 ≤ foot w n t := (clock_strict w hn).le_iff_le.mp (by
    rw [clock_zero,clock_foot w hn]
    exact ht.1)
  have he := clock_growth w hn h0
  rw [clock_zero,clock_foot w hn] at he
  exact ⟨h0,by linarith only [he,mul_nonneg hn h0]⟩

theorem foot_cont (w : Signal) {n : ℝ} (hn : 0 ≤ n) : Continuous (foot w n) := by
  refine LipschitzWith.continuous (K := 1) (lipschitzWith_iff_dist_le_mul.mpr ?_)
  intro s t
  have ha := clock_lower w hn (foot w n s) (foot w n t)
  rw [clock_foot w hn,clock_foot w hn] at ha
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hn])).trans ha

theorem foot_deriv (w : Signal) {n : ℝ} (hn : 0 ≤ n) (t : ℝ) :
    HasDerivAt (foot w n) (1/(1+n*w.a (foot w n t))) t := by
  have h : 0 < w.a (foot w n t) := by linarith only [(w.range (foot w n t)).1]
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse (foot_cont w hn).continuousAt
    (clock_deriv w n _) (by positivity) (Filter.Eventually.of_forall (clock_foot w hn))

theorem front_deriv (w : Signal) (t : ℝ) :
    HasDerivAt (front w) (ratio (w.a (foot w 1 t))) t := by
  apply ((primitive_deriv w _).comp t (foot_deriv w (n := 1) (by norm_num) t)).congr_deriv
  simp [ratio,div_eq_mul_inv]

theorem back_deriv (w : Signal) (t : ℝ) :
    HasDerivAt (back w) (echo (w.a (foot w 2 t))) t := by
  apply ((primitive_deriv w _).comp t (foot_deriv w (n := 2) (by norm_num) t)).congr_deriv
  simp [echo,div_eq_mul_inv]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.primitive_deriv
#print axioms Kasumi.Echo.clock_deriv
#print axioms Kasumi.Echo.clock_zero
#print axioms Kasumi.Echo.clock_growth
#print axioms Kasumi.Echo.clock_strict
#print axioms Kasumi.Echo.clock_lower
#print axioms Kasumi.Echo.clock_onto
#print axioms Kasumi.Echo.clock_foot
#print axioms Kasumi.Echo.foot_clock
#print axioms Kasumi.Echo.foot_mem
#print axioms Kasumi.Echo.foot_cont
#print axioms Kasumi.Echo.foot_deriv
#print axioms Kasumi.Echo.front_deriv
#print axioms Kasumi.Echo.back_deriv
