import echo_drive

/-! The sheet launches equal increments to the left and the right. Its velocity
is continuous, while the pressure jump accounts for the work taken from heat.
The incoming return at the sheet has not yet seen the additional drive. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory Kasumi.Bath

def sheetIntegral (d : Program) (w : History) (s : ℝ) := ∫ r in (0:ℝ)..s, boost d w r

theorem sheet_zero (d : Program) (w : History) {s : ℝ} (hs : s ≤ 0) :
    sheetIntegral d w s = 0 := by
  unfold sheetIntegral
  rw [intervalIntegral.integral_symm]
  have hz : (∫ r in s..(0:ℝ), boost d w r) = ∫ _ in s..(0:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    exact fun _ hx => boost_zero d w hx.2
  rw [hz]
  simp

theorem sheet_primitive (d : Program) (w : History) (s : ℝ) :
    primitive (signal d w) s = primitive d.base s + sheetIntegral d w (s-lag) := by
  have hi : Continuous (fun r => boost d w (r-lag)) :=
    (boost_cont d w).comp (continuous_id.sub continuous_const)
  have hj := intervalIntegral.integral_add_adjacent_intervals
    ((boost_cont d w).intervalIntegrable 0 (-lag) (μ := volume))
    ((boost_cont d w).intervalIntegrable (-lag) (s-lag))
  have hz := sheet_zero d w (show -lag ≤ 0 by norm_num [lag])
  unfold sheetIntegral at hz
  rw [hz,zero_add] at hj
  change (∫ r in (0:ℝ)..s, d.base.a r + boost d w (r-lag)) = _
  rw [intervalIntegral.integral_add (d.base.cont.intervalIntegrable _ _)
    (hi.intervalIntegrable _ _),intervalIntegral.integral_comp_sub_right (boost d w) lag,
    zero_sub,hj]
  rfl

theorem base_foot (d : Program) (w : History) {s : ℝ} (hs : s ≤ 1) :
    foot (signal d w) 2 s = foot d.base 2 s ∧ foot d.base 2 s ≤ lag := by
  have hn : (0:ℝ) ≤ 2 := by norm_num
  have hl := clock_growth d.base (n := 2) hn (show 0 ≤ lag by norm_num [lag])
  rw [clock_zero] at hl
  have h : foot d.base 2 s ≤ lag := (clock_strict d.base hn).le_iff_le.mp (by
    rw [clock_foot d.base hn]
    unfold lag at *
    linarith only [hs,hl])
  refine ⟨(clock_strict (signal d w) hn).injective ?_,h⟩
  rw [clock_foot _ hn]
  have he := clock_foot d.base hn s
  unfold clock at he ⊢
  rw [sheet_primitive,sheet_zero d w (sub_nonpos.mpr h),add_zero,he]

theorem back_prefix (d : Program) (w : History) {s : ℝ} (hs : s ≤ 1) :
    back (signal d w) s = back d.base s := by
  obtain ⟨he,hl⟩ := base_foot d w hs
  rw [back,back,he,sheet_primitive,sheet_zero d w (sub_nonpos.mpr hl),add_zero]

theorem ret_cut (d : Program) (w : History) {t : ℝ} (ht : t ∈ slab) :
    ret (signal d w) t (-lag) = ret d.base t (-lag) := by
  obtain ⟨he,hl⟩ := base_foot d w (show t + -lag ≤ 1 by
    unfold lag
    linarith only [ht.2])
  rw [ret,ret,he]
  simp only [signal,boost_zero d w (sub_nonpos.mpr hl),add_zero]

def leftBack (d : Program) (w : History) (s : ℝ) :=
  ret d.base s 0 + boost d w (s+lag)
def leftVel (d : Program) (w : History) (t x : ℝ) :=
  velocity (d.base.a (t-x)) (leftBack d w (t+x))
def leftStress (d : Program) (w : History) (t x : ℝ) :=
  load (d.base.a (t-x)) (leftBack d w (t+x))
def leftFlux (d : Program) (w : History) (x t : ℝ) :=
  leftStress d w t x * leftVel d w t x
def leftTravel (d : Program) (w : History) (t x : ℝ) :=
  offset/2 * (primitive d.base (t-x) + back d.base (t+x) + sheetIntegral d w (t+x+lag))

theorem sheet_displacement (d : Program) (w : History) {t : ℝ} (ht : t ∈ slab) :
    travel (signal d w) t (-lag) = leftTravel d w t (-lag) := by
  have hs : t + -lag ≤ 1 := by unfold lag; linarith only [ht.2]
  rw [travel,leftTravel,sheet_primitive,back_prefix d w hs,max_eq_left
    (show -lag ≤ 0 by norm_num [lag]),sub_neg_eq_add,add_sub_cancel_right,
    show t + -lag + lag = t by ring]
  ring

theorem sheet_velocity (d : Program) (w : History) {t : ℝ} (ht : t ∈ slab) :
    vel (signal d w) t (-lag) = leftVel d w t (-lag) := by
  rw [vel,ret_cut d w ht]
  simp only [inc,signal,leftVel,leftBack,ret,velocity,sub_neg_eq_add,
    add_sub_cancel_right,add_zero,show t + -lag + lag = t by ring]
  ring

theorem sheet_force (d : Program) (w : History) {t : ℝ} (ht : t ∈ slab) :
    stress (signal d w) t (-lag) - leftStress d w t (-lag) = offset * boost d w t := by
  rw [stress,ret_cut d w ht]
  simp only [inc,signal,leftStress,leftBack,ret,load,sub_neg_eq_add,
    add_sub_cancel_right,add_zero,show t + -lag + lag = t by ring]
  ring

theorem source_balance (d : Program) (w : History) {t : ℝ} (ht : t ∈ slab) :
    flux (signal d w) lag t = leftFlux d w (-lag) t + power d w t := by
  have hf := sub_eq_iff_eq_add.mp (sheet_force d w ht)
  rw [flux,leftFlux,hf,← sheet_velocity d w ht,power,vel,ret_cut d w ht,inc,sub_neg_eq_add]
  ring

end Kasumi.Echo
end
#print axioms Kasumi.Echo.sheet_zero
#print axioms Kasumi.Echo.sheet_primitive
#print axioms Kasumi.Echo.base_foot
#print axioms Kasumi.Echo.back_prefix
#print axioms Kasumi.Echo.ret_cut
#print axioms Kasumi.Echo.sheet_displacement
#print axioms Kasumi.Echo.sheet_velocity
#print axioms Kasumi.Echo.sheet_force
#print axioms Kasumi.Echo.source_balance
