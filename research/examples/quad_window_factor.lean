import wave_heat_rational
import quad_cube

/-! A compactly supported C¹ tensor quartic for measured wave integrals.
Clipping the normalized coordinate makes the slope estimate global.
All values and the time derivative at rational tags are rational. -/
noncomputable section

namespace Kasumi.Drive.Window
open General Coupled Set Metric MeasureTheory

/-- One factor, with no smoothness requirement on a cutoff function. -/
def bump (R x : ℝ) := (max 0 (1 - (x/R)^2))^2

def rate (R x : ℝ) := -(4/R) * (x/R) * max 0 (1 - (x/R)^2)

def clip (x : ℝ) := max (min x 1) (-1)

variable {R : ℝ}

theorem bump_smooth (R : ℝ) : ContDiff ℝ 1 (bump R) := by
  have he : bump R = Evolve.start ∘ (fun y : ℝ => 1 - (y/R)^2) :=
    funext fun t => by simp only [bump, Function.comp_apply, Evolve.start, max_comm]
  rw [he]
  exact Evolve.start_smooth.comp (contDiff_const.sub ((contDiff_id.div_const R).pow 2))

theorem bump_deriv (R x : ℝ) : HasDerivAt (bump R) (rate R x) x := by
  have he : bump R = Evolve.start ∘ (fun y : ℝ => 1 - (y/R)^2) :=
    funext fun t => by simp only [bump, Function.comp_apply, Evolve.start, max_comm]
  rw [he]
  have g := (Evolve.start_rate _).comp x ((((hasDerivAt_id' x).div_const R).pow 2).const_sub 1)
  convert g using 1
  simp only [rate, max_comm (0 : ℝ), Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem bump_range (R x : ℝ) : 0 ≤ bump R x ∧ bump R x ≤ 1 := by
  have h : max 0 (1 - (x/R)^2) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (sq_nonneg _))
  exact ⟨sq_nonneg _, pow_le_one₀ (le_max_left _ _) h⟩

theorem bump_bound (R x : ℝ) : |bump R x| ≤ 1 := by
  rw [abs_of_nonneg (bump_range R x).1]
  exact (bump_range R x).2

theorem bump_vanish (hr : 0 < R) {x : ℝ} (hx : R ≤ |x|) : bump R x = 0 := by
  have he : 1 ≤ |x/R| := by
    rw [abs_div, abs_of_pos hr]
    exact (one_le_div hr).mpr hx
  have h : 1 ≤ (x/R)^2 := by simpa using one_le_pow₀ he (n := 2)
  rw [bump, max_eq_left (sub_nonpos.mpr h)]
  norm_num

theorem clip_bound (x : ℝ) : |clip x| ≤ 1 := by
  rw [clip, abs_le]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩

theorem clip_slope (x y : ℝ) : |clip x - clip y| ≤ |x-y| :=
  (abs_max_sub_max_le_abs _ _ _).trans
    ((abs_min_sub_min_le_max x 1 y 1).trans (max_le le_rfl (by simp)))

theorem clipped_cubic (t : ℝ) :
    -(t * max 0 (1-t^2)) = (clip t)^3 - clip t := by
  rcases le_total t (-1) with h | h
  · rw [clip, min_eq_left (by linarith : t ≤ 1), max_eq_right h,
      max_eq_left (by nlinarith : 1-t^2 ≤ 0)]
    ring
  rcases le_total t 1 with h' | h'
  · rw [clip, min_eq_left h', max_eq_left h,
      max_eq_right (by nlinarith : 0 ≤ 1-t^2)]
    ring
  rw [clip, min_eq_right h', max_eq_left (by norm_num : (-1:ℝ) ≤ 1),
    max_eq_left (by nlinarith : 1-t^2 ≤ 0)]
  ring

theorem rate_eq (R x : ℝ) : rate R x = 4/R * ((clip (x/R))^3 - clip (x/R)) := by
  rw [rate, ← clipped_cubic]
  ring

theorem cubic_envelope {t : ℝ} (h : |t| ≤ 1) : |t^3-t| ≤ 2/5 := by
  have hb : 0 ≤ 1-t^2 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [show t^3-t = -(t*(1-t^2)) by ring,abs_neg,abs_mul,abs_of_nonneg hb,
    ← sq_abs t]
  have ht := abs_nonneg t
  rcases le_total |t| (2/5) with u|u
  · exact (mul_le_of_le_one_right ht (sub_le_self _ (sq_nonneg _))).trans u
  nlinarith only [u,mul_nonneg (sq_nonneg (|t|-3/5)) (show 0 ≤ |t|+6/5 by positivity)]

theorem cubic_slope {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |(s^3-s)-(t^3-t)| ≤ 2*|s-t| := by
  have ha : s^2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have hb : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hw : |s^2+s*t+t^2-1| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s+t),sq_nonneg (s-t)]
  rw [show (s^3-s)-(t^3-t) = (s^2+s*t+t^2-1)*(s-t) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)

theorem rate_bound (hr : 0 < R) (x : ℝ) : |rate R x| ≤ 8/(5*R) := by
  rw [rate_eq,abs_mul,abs_of_pos (by positivity : 0 < 4/R)]
  calc
    _ ≤ 4/R * (2/5) := mul_le_mul_of_nonneg_left (cubic_envelope (clip_bound _)) (by positivity)
    _ = _ := by ring

theorem rate_slope (hr : 0 < R) (x y : ℝ) : |rate R x - rate R y| ≤ 8/R^2 * |x-y| := by
  rw [rate_eq,rate_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 4/R)]
  have hc := clip_slope (x/R) (y/R)
  rw [← sub_div,abs_div,abs_of_pos hr] at hc
  have h := (cubic_slope (clip_bound (x/R)) (clip_bound (y/R))).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 4/R by positivity)).trans_eq (by ring)

theorem bump_slope (hr : 0 < R) (x y : ℝ) : |bump R x - bump R y| ≤ 8/(5*R) * |x-y| := by
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (bump_deriv R t).differentiableAt) _ convex_univ (mem_univ y) (mem_univ x)
  intro t _
  rw [(bump_deriv R t).deriv,Real.norm_eq_abs]
  exact rate_bound hr t

end Kasumi.Drive.Window

#print axioms Kasumi.Drive.Window.bump_smooth
#print axioms Kasumi.Drive.Window.bump_deriv
#print axioms Kasumi.Drive.Window.bump_range
#print axioms Kasumi.Drive.Window.bump_bound
#print axioms Kasumi.Drive.Window.bump_vanish
#print axioms Kasumi.Drive.Window.clip_bound
#print axioms Kasumi.Drive.Window.clip_slope
#print axioms Kasumi.Drive.Window.clipped_cubic
#print axioms Kasumi.Drive.Window.rate_eq
#print axioms Kasumi.Drive.Window.cubic_envelope
#print axioms Kasumi.Drive.Window.cubic_slope
#print axioms Kasumi.Drive.Window.rate_bound
#print axioms Kasumi.Drive.Window.rate_slope
#print axioms Kasumi.Drive.Window.bump_slope
