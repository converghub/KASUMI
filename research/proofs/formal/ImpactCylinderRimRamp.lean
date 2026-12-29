import ImpactCylinderRimMinimax

/-! Explicit C¹ clamped cubic profiles. The derivative is a continuous
pulse of compact support, so the graph walls have no corner. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

def pulse (x : ℝ) := 6*max 0 (x*(1-x))
def rise (x : ℝ) := ∫ t in (0:ℝ)..x, pulse t
def cubic (x : ℝ) := 3*x^2 - 2*x^3
def bulge (x : ℝ) := 4*x*(1-x)

theorem pulse_continuous : Continuous pulse := by
  unfold pulse
  fun_prop

theorem rise_smooth : ContDiff ℝ 1 rise := by
  have h (x : ℝ) : HasDerivAt rise (pulse x) x :=
    intervalIntegral.integral_hasDerivAt_right (pulse_continuous.intervalIntegrable _ _)
      (pulse_continuous.stronglyMeasurableAtFilter _ _) pulse_continuous.continuousAt
  rw [contDiff_one_iff_deriv,show deriv rise = pulse from funext fun x => (h x).deriv]
  exact ⟨fun x => (h x).differentiableAt,pulse_continuous⟩

theorem rise_core {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : rise x = cubic x := by
  have hd (y : ℝ) (hy : y ∈ uIcc 0 x) : HasDerivAt cubic (pulse y) y := by
    rw [uIcc_of_le hx.1] at hy
    apply ((((hasDerivAt_id' y).pow 2).const_mul 3).sub
      (((hasDerivAt_id' y).pow 3).const_mul 2)).congr_deriv
    rw [pulse,max_eq_right (mul_nonneg hy.1 (sub_nonneg.mpr (hy.2.trans hx.2)))]
    norm_num
    ring
  rw [rise,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (pulse_continuous.intervalIntegrable _ _)]
  norm_num [cubic]

theorem rise_before {x : ℝ} (hx : x ≤ 0) : rise x = 0 := by
  have he : EqOn pulse (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_ge hx]
    intro y hy
    simp [pulse,max_eq_left (mul_nonpos_of_nonpos_of_nonneg hy.2 (show 0 ≤ 1-y by linarith [hy.2]))]
  rw [rise,intervalIntegral.integral_congr he]
  simp

theorem rise_after {x : ℝ} (hx : 1 ≤ x) : rise x = 1 := by
  have he : EqOn pulse (fun _ => 0) (uIcc 1 x) := by
    rw [uIcc_of_le hx]
    intro y hy
    simp [pulse,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hy.1)
      (sub_nonpos.mpr hy.1))]
  have h : (∫ t in (0:ℝ)..1, pulse t) = cubic 1 := rise_core ⟨zero_le_one,le_rfl⟩
  rw [rise,← intervalIntegral.integral_add_adjacent_intervals
    (pulse_continuous.intervalIntegrable 0 1) (pulse_continuous.intervalIntegrable 1 x),
    intervalIntegral.integral_congr he,h]
  norm_num [cubic]

theorem rise_range (x : ℝ) : rise x ∈ Icc (0:ℝ) 1 := by
  rcases le_total x 0 with h|h
  · rw [rise_before h]; exact ⟨le_rfl,zero_le_one⟩
  rcases le_total 1 x with k|k
  · rw [rise_after k]; exact ⟨zero_le_one,le_rfl⟩
  rw [rise_core ⟨h,k⟩,cubic]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr k)]
  nlinarith [mul_nonneg (sq_nonneg (1-x)) h,sq_nonneg (1-x)]

theorem bulge_range {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : bulge x ∈ Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2),?_⟩
  unfold bulge
  nlinarith [sq_nonneg (2*x-1)]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.pulse_continuous
#print axioms Kasumi.Impact.Atlas.Cylinder.rise_smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.rise_core
#print axioms Kasumi.Impact.Atlas.Cylinder.rise_before
#print axioms Kasumi.Impact.Atlas.Cylinder.rise_after
#print axioms Kasumi.Impact.Atlas.Cylinder.rise_range
#print axioms Kasumi.Impact.Atlas.Cylinder.bulge_range
