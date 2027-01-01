import echo_fields
import echo_clock

/-! A continuous incident invariant need not have a classical derivative.
Two continuous potentials suffice to recover the local mass and momentum
equations. Their values agree with the stationary state at the shock. -/
noncomputable section
namespace Kasumi.Echo
open Set Filter MeasureTheory Kasumi.Bath

theorem primitive_increment (w : Signal) {s t : ℝ} (h : s ≤ t) :
    primitive w t - primitive w s ∈ Icc (2*(t-s)) (4*(t-s)) := by
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (w.cont.intervalIntegrable 0 s (μ := volume)) (w.cont.intervalIntegrable s t)
  have hl := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := (2:ℝ)))
    (w.cont.intervalIntegrable s t (μ := volume)) (fun a _ => (w.range a).1)
  have hr := intervalIntegral.integral_mono_on h (w.cont.intervalIntegrable s t (μ := volume))
    (intervalIntegrable_const (c := (4:ℝ))) (fun a _ => (w.range a).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hr
  unfold primitive
  constructor <;> linarith only [ha,hl,hr]

theorem incident_front (w : Signal) (t : ℝ) : t - front w t = foot w 1 t := by
  have he := clock_foot w (n := 1) one_pos.le t
  unfold clock at he
  unfold front
  linarith only [he]

theorem return_front (w : Signal) (t : ℝ) : foot w 2 (t + front w t) = foot w 1 t := by
  have he : t + front w t = clock w 2 (foot w 1 t) := by
    have hf := incident_front w t
    unfold front at hf
    unfold clock front
    linarith only [hf]
  rw [he,foot_clock w (by norm_num)]

theorem front_nonnegative (w : Signal) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ front w t := by
  have hs : 0 ≤ foot w 1 t := (clock_strict w one_pos.le).le_iff_le.mp (by
    rw [clock_zero,clock_foot w one_pos.le]
    exact ht)
  have hh := clock_growth w one_pos.le hs
  rw [clock_zero,clock_foot w one_pos.le] at hh
  linarith only [hh,hs,incident_front w t]

theorem travel_front (w : Signal) {t : ℝ} (ht : 0 ≤ t) : travel w t (front w t) = 0 := by
  rw [travel,incident_front,back,return_front,max_eq_right (front_nonnegative w ht)]
  unfold front
  ring

theorem potential_front (w : Signal) (t : ℝ) : potential w t (front w t) = 0 := by
  rw [potential,incident_front,back,return_front,sub_self,mul_zero]

theorem move_cont (w : Signal) : Continuous (Function.uncurry (move w)) := by
  have hf : Continuous (front w) :=
    continuous_iff_continuousAt.mpr fun t => (front_deriv w t).continuousAt
  have hp : Continuous (primitive w) :=
    continuous_iff_continuousAt.mpr fun t => (primitive_deriv w t).continuousAt
  have hb : Continuous (back w) :=
    continuous_iff_continuousAt.mpr fun t => (back_deriv w t).continuousAt
  unfold Function.uncurry move travel
  fun_prop

theorem impulse_cont (w : Signal) : Continuous (Function.uncurry (impulse w)) := by
  have hf : Continuous (front w) :=
    continuous_iff_continuousAt.mpr fun t => (front_deriv w t).continuousAt
  have hp : Continuous (primitive w) :=
    continuous_iff_continuousAt.mpr fun t => (primitive_deriv w t).continuousAt
  have hb : Continuous (back w) :=
    continuous_iff_continuousAt.mpr fun t => (back_deriv w t).continuousAt
  unfold Function.uncurry impulse potential
  fun_prop

theorem travel_time (w : Signal) (t x : ℝ) :
    HasDerivAt (fun s => travel w s x) (vel w t x) t := by
  have ha := (primitive_deriv w _).comp t ((hasDerivAt_id' t).sub_const x)
  have hb := (back_deriv w _).comp t ((hasDerivAt_id' t).add_const x)
  apply (((ha.add hb).const_mul (offset/2)).sub_const (offset*max 0 x)).congr_deriv
  simp only [vel,velocity,inc,ret]
  ring

theorem travel_space (w : Signal) (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (travel w t) (-stress w t x - (if 0 < x then offset else 0)) x := by
  have ha := (primitive_deriv w _).comp x ((hasDerivAt_id' x).const_sub t)
  have hb := (back_deriv w _).comp x ((hasDerivAt_id' x).const_add t)
  have hc : HasDerivAt (fun y => offset*max 0 y) (if 0 < x then offset else 0) x := by
    rcases lt_or_gt_of_ne hx with h|h
    · rw [if_neg (not_lt.mpr h.le)]
      apply (hasDerivAt_const x (offset*(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [max_eq_left (le_of_lt hy)]
    · rw [if_pos h]
      apply (((hasDerivAt_id' x).const_mul offset).congr_deriv (mul_one _)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      rw [max_eq_right (le_of_lt hy)]
  apply (((ha.add hb).const_mul (offset/2)).sub hc).congr_deriv
  simp only [stress,load,inc,ret]
  ring

theorem potential_time (w : Signal) (t x : ℝ) :
    HasDerivAt (fun s => potential w s x) (-stress w t x) t := by
  have ha := (primitive_deriv w _).comp t ((hasDerivAt_id' t).sub_const x)
  have hb := (back_deriv w _).comp t ((hasDerivAt_id' t).add_const x)
  apply ((hb.sub ha).const_mul (offset/2)).congr_deriv
  simp only [stress,load,inc,ret]
  ring

theorem potential_space (w : Signal) (t x : ℝ) :
    HasDerivAt (potential w t) (vel w t x) x := by
  have ha := (primitive_deriv w _).comp x ((hasDerivAt_id' x).const_sub t)
  have hb := (back_deriv w _).comp x ((hasDerivAt_id' x).const_add t)
  apply ((hb.sub ha).const_mul (offset/2)).congr_deriv
  simp only [vel,velocity,inc,ret]
  ring

theorem local_cont (w : Signal) :
    Continuous (Function.uncurry (vel w)) ∧ Continuous (Function.uncurry (stress w)) := by
  have hf : Continuous (foot w 2) := foot_cont w (by norm_num)
  have hu := w.cont
  have he : Continuous (fun s => echo (w.a s)) := by
    apply hu.div (continuous_const.add (continuous_const.mul hu))
    intro s
    linarith only [(w.range s).1]
  have hi : Continuous (Function.uncurry (inc w)) :=
    hu.comp (continuous_fst.sub continuous_snd)
  have hr : Continuous (Function.uncurry (ret w)) :=
    he.comp (hf.comp (continuous_fst.add continuous_snd))
  exact ⟨(continuous_const.mul (hi.add hr)).div_const _,
    (continuous_const.mul (hi.sub hr)).div_const _⟩

theorem behind_front (w : Signal) (t x : ℝ) (h : x < front w t) :
    HasDerivAt (fun s => move w s x) (vel w t x) t ∧
    HasDerivAt (fun s => impulse w s x) (-stress w t x) t ∧
    HasDerivAt (impulse w t) (vel w t x) x ∧
    (x ≠ 0 → HasDerivAt (move w t) (-stress w t x - (if 0 < x then offset else 0)) x) := by
  have ht := (front_deriv w t).continuousAt.eventually (Ioi_mem_nhds h)
  refine ⟨?_,?_,?_,fun hx => ?_⟩
  · apply (travel_time w t x).congr_of_eventuallyEq
    filter_upwards [ht] with s hs
    exact congrArg (travel w s) (min_eq_left (le_of_lt hs))
  · apply (potential_time w t x).congr_of_eventuallyEq
    filter_upwards [ht] with s hs
    exact congrArg (potential w s) (min_eq_left (le_of_lt hs))
  · apply (potential_space w t x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact congrArg (potential w t) (min_eq_left (le_of_lt hy))
  · apply (travel_space w t hx).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact congrArg (travel w t) (min_eq_left (le_of_lt hy))

theorem ahead_front (w : Signal) {t x : ℝ} (ht : 0 ≤ t) (hx : front w t ≤ x) :
    move w t x = 0 ∧ impulse w t x = 0 := by
  rw [move,impulse,min_eq_right hx,travel_front w ht,potential_front]
  exact ⟨rfl,rfl⟩

theorem back_monotone (w : Signal) : Monotone (back w) := by
  intro s t h
  have hf : foot w 2 s ≤ foot w 2 t := (clock_strict w (n := 2) (by norm_num)).le_iff_le.mp
    (by rw [clock_foot w (by norm_num),clock_foot w (by norm_num)]; exact h)
  exact sub_nonneg.mp ((mul_nonneg (by norm_num) (sub_nonneg.mpr hf)).trans
    (primitive_increment w hf).1)

theorem map_lower (w : Signal) (t : ℝ) {x y : ℝ} (h : x ≤ y) :
    5/8 * (y-x) ≤ (y + move w t y) - (x + move w t x) := by
  let a := min x (front w t)
  let b := min y (front w t)
  have hh : a ≤ b := min_le_min h le_rfl
  have hs : b-a ≤ y-x := by
    unfold a b
    rcases le_total (front w t) x with hp|hp
    · rw [min_eq_right hp,min_eq_right (hp.trans h),sub_self]
      exact sub_nonneg.mpr h
    · rw [min_eq_left hp]
      exact sub_le_sub (min_le_left _ _) le_rfl
  have ht : max 0 b - max 0 a ≤ b-a := by
    rcases le_total b 0 with hb|hb
    · rw [max_eq_left hb,max_eq_left (hh.trans hb),sub_self]
      exact sub_nonneg.mpr hh
    · rw [max_eq_right hb]
      exact sub_le_sub le_rfl (le_max_right _ _)
  have hu := (primitive_increment w (sub_le_sub (le_refl t) hh)).2
  have hv := back_monotone w (add_le_add (le_refl t) hh)
  change 5/8 * (y-x) ≤ (y + travel w t b) - (x + travel w t a)
  unfold travel offset
  linarith only [ht,hs,hu,hv]

theorem strict_map (w : Signal) (t : ℝ) : StrictMono (fun x => x + move w t x) := by
  intro x y h
  exact sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr h)).trans_le (map_lower w t h.le))

theorem strict_reference (w : Signal) (t : ℝ) {R : ℝ → ℝ}
    (h : Monotone (fun x => R x - x)) : StrictMono (fun x => R x + move w t x) := by
  intro x y hxy
  have hm := strict_map w t hxy
  have hr := h hxy.le
  dsimp only at hm hr ⊢
  linarith only [hm,hr]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.primitive_increment
#print axioms Kasumi.Echo.incident_front
#print axioms Kasumi.Echo.return_front
#print axioms Kasumi.Echo.front_nonnegative
#print axioms Kasumi.Echo.travel_front
#print axioms Kasumi.Echo.potential_front
#print axioms Kasumi.Echo.move_cont
#print axioms Kasumi.Echo.impulse_cont
#print axioms Kasumi.Echo.travel_time
#print axioms Kasumi.Echo.travel_space
#print axioms Kasumi.Echo.potential_time
#print axioms Kasumi.Echo.potential_space
#print axioms Kasumi.Echo.local_cont
#print axioms Kasumi.Echo.behind_front
#print axioms Kasumi.Echo.ahead_front
#print axioms Kasumi.Echo.back_monotone
#print axioms Kasumi.Echo.map_lower
#print axioms Kasumi.Echo.strict_map
#print axioms Kasumi.Echo.strict_reference
