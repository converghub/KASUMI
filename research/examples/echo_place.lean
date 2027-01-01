import echo_solid
import echo_mechanics

/-! Potentials to the left of the sheet, their traces, and a quantitative
noninterpenetration bound across the entire device. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory Kasumi.Bath

def leftPotential (d : Program) (w : History) (t x : ℝ) :=
  offset/2 * (back d.base (t+x) + sheetIntegral d w (t+x+lag) - primitive d.base (t-x))

def motion (d : Program) (w : History) (t x : ℝ) :=
  if x < -lag then leftTravel d w t x else move (signal d w) t x

theorem sheet_deriv (d : Program) (w : History) (t : ℝ) :
    HasDerivAt (sheetIntegral d w) (boost d w t) t :=
  intervalIntegral.integral_hasDerivAt_right ((boost_cont d w).intervalIntegrable 0 t)
    (boost_cont d w).stronglyMeasurable.stronglyMeasurableAtFilter
    (boost_cont d w).continuousAt

theorem leftTravel_time (d : Program) (w : History) (t x : ℝ) :
    HasDerivAt (fun s => leftTravel d w s x) (leftVel d w t x) t := by
  have ha := (primitive_deriv d.base _).comp t ((hasDerivAt_id' t).sub_const x)
  have hb := (back_deriv d.base _).comp t ((hasDerivAt_id' t).add_const x)
  have hc := (sheet_deriv d w _).comp t (((hasDerivAt_id' t).add_const x).add_const lag)
  apply (((ha.add hb).add hc).const_mul (offset/2)).congr_deriv
  simp only [leftVel,velocity,leftBack,ret,add_zero]
  ring

theorem leftTravel_space (d : Program) (w : History) (t x : ℝ) :
    HasDerivAt (leftTravel d w t) (-leftStress d w t x) x := by
  have ha := (primitive_deriv d.base _).comp x ((hasDerivAt_id' x).const_sub t)
  have hb := (back_deriv d.base _).comp x ((hasDerivAt_id' x).const_add t)
  have hc := (sheet_deriv d w _).comp x (((hasDerivAt_id' x).const_add t).add_const lag)
  apply (((ha.add hb).add hc).const_mul (offset/2)).congr_deriv
  simp only [leftStress,load,leftBack,ret,add_zero]
  ring

theorem leftPotential_time (d : Program) (w : History) (t x : ℝ) :
    HasDerivAt (fun s => leftPotential d w s x) (-leftStress d w t x) t := by
  have ha := (primitive_deriv d.base _).comp t ((hasDerivAt_id' t).sub_const x)
  have hb := (back_deriv d.base _).comp t ((hasDerivAt_id' t).add_const x)
  have hc := (sheet_deriv d w _).comp t (((hasDerivAt_id' t).add_const x).add_const lag)
  apply (((hb.add hc).sub ha).const_mul (offset/2)).congr_deriv
  simp only [leftStress,load,leftBack,ret,add_zero]
  ring

theorem leftPotential_space (d : Program) (w : History) (t x : ℝ) :
    HasDerivAt (leftPotential d w t) (leftVel d w t x) x := by
  have ha := (primitive_deriv d.base _).comp x ((hasDerivAt_id' x).const_sub t)
  have hb := (back_deriv d.base _).comp x ((hasDerivAt_id' x).const_add t)
  have hc := (sheet_deriv d w _).comp x (((hasDerivAt_id' x).const_add t).add_const lag)
  apply (((hb.add hc).sub ha).const_mul (offset/2)).congr_deriv
  simp only [leftVel,velocity,leftBack,ret,add_zero]
  ring

theorem sheet_impulse (d : Program) (w : History) {t : ℝ} (ht : t ∈ slab) :
    leftPotential d w t (-lag) - impulse (signal d w) t (-lag) =
      offset * sheetIntegral d w t := by
  have hs : t + -lag ≤ 1 := by unfold lag; linarith only [ht.2]
  have h := (show -lag ≤ 0 by norm_num [lag]).trans (front_nonnegative (signal d w) ht.1)
  rw [leftPotential,impulse,min_eq_left h,potential,back_prefix d w hs,sheet_primitive,
    sub_neg_eq_add,add_sub_cancel_right,show t + -lag + lag = t by ring]
  ring

theorem motion_left (d : Program) (w : History) {t x : ℝ} (ht : t ∈ slab) (hx : x ≤ -lag) :
    motion d w t x = leftTravel d w t x := by
  rcases hx.eq_or_lt with h|h
  · have hh := (show -lag ≤ 0 by norm_num [lag]).trans (front_nonnegative (signal d w) ht.1)
    rw [h,motion,if_neg (lt_irrefl _),move,min_eq_left hh,sheet_displacement d w ht]
  · exact if_pos h

theorem left_bound (d : Program) (w : History) (t : ℝ) {x y : ℝ} (h : x ≤ y) :
    5/8 * (y-x) ≤ (y + leftTravel d w t y) - (x + leftTravel d w t x) := by
  have hu := (primitive_increment d.base (sub_le_sub (le_refl t) h)).2
  have hv := back_monotone d.base (add_le_add (le_refl t) h)
  have ha : t+x+lag ≤ t+y+lag := by linarith only [h]
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((boost_cont d w).intervalIntegrable 0 (t+x+lag) (μ := volume))
    ((boost_cont d w).intervalIntegrable (t+x+lag) (t+y+lag))
  have hp := intervalIntegral.integral_nonneg (μ := volume) ha
    (f := boost d w) (fun r _ => (boost_bounds d w r).1)
  unfold leftTravel sheetIntegral offset
  linarith only [h,hu,hv,hi,hp]

theorem material_lower (d : Program) (w : History) {t x y : ℝ}
    (ht : t ∈ slab) (h : x ≤ y) :
    5/8 * (y-x) ≤ (y + motion d w t y) - (x + motion d w t x) := by
  by_cases hy : y < -lag
  · rw [motion_left d w ht hy.le,motion_left d w ht (h.trans hy.le)]
    exact left_bound d w t h
  by_cases hx : x < -lag
  · have hl := left_bound d w t hx.le
    have hr := map_lower (signal d w) t (not_lt.mp hy)
    rw [← motion_left d w ht (le_refl (-lag)),motion,if_neg (lt_irrefl _)] at hl
    rw [motion_left d w ht hx.le,motion,if_neg hy]
    linarith only [hl,hr]
  · rw [motion,motion,if_neg hx,if_neg hy]
    exact map_lower (signal d w) t h

theorem material_order (d : Program) (w : History) {t : ℝ} (ht : t ∈ slab) :
    StrictMono (fun x => x + motion d w t x) := by
  intro x y h
  exact sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr h)).trans_le (material_lower d w ht h.le))

theorem ordered_reference (d : Program) (w : History) {t : ℝ} (ht : t ∈ slab)
    (R : ℝ → ℝ) (hr : Monotone (fun x => R x - x)) :
    StrictMono (fun x => R x + motion d w t x) := by
  intro x y hxy
  have hm := material_order d w ht hxy
  have h := hr hxy.le
  dsimp only at hm h ⊢
  linarith only [hm,h]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.sheet_deriv
#print axioms Kasumi.Echo.leftTravel_time
#print axioms Kasumi.Echo.leftTravel_space
#print axioms Kasumi.Echo.leftPotential_time
#print axioms Kasumi.Echo.leftPotential_space
#print axioms Kasumi.Echo.sheet_impulse
#print axioms Kasumi.Echo.motion_left
#print axioms Kasumi.Echo.left_bound
#print axioms Kasumi.Echo.material_lower
#print axioms Kasumi.Echo.material_order
#print axioms Kasumi.Echo.ordered_reference
