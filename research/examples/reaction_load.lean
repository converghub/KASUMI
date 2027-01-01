import EvolveMotion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A compressive Riemann boundary for unit incident density and sound
speed. Negative relative speeds disconnect the inlet. No rarefaction
solver is invoked on that branch. -/
noncomputable section
namespace Kasumi.Reaction

def mach (r : ℝ) := (3*r + Real.sqrt (9*r^2+16))/4
def push (r : ℝ) := mach (max r 0) * max r 0
def heat (r : ℝ) := push r * max r 0 * ((mach (max r 0))^2-1) /
  (2*((mach (max r 0))^2+2))

theorem mach_one {r : ℝ} (h : 0 ≤ r) : 1 ≤ mach r := by
  have hx : (4:ℝ) ≤ Real.sqrt (9*r^2+16) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  unfold mach
  linarith

theorem mach_eq (r : ℝ) : 2*(mach r)^2=3*r*mach r+2 := by
  unfold mach
  nlinarith only [Real.sq_sqrt (show 0 ≤ 9*r^2+16 by positivity)]

theorem mach_strict {r : ℝ} (h : 0 < r) : 1 < mach r := by
  have hx : (4:ℝ) ≤ Real.sqrt (9*r^2+16) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  unfold mach
  linarith

theorem mach_mono {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) : mach r ≤ mach s := by
  unfold mach
  gcongr

theorem push_nonneg (r : ℝ) : 0 ≤ push r :=
  mul_nonneg (zero_le_one.trans (mach_one (le_max_right r 0))) (le_max_right r 0)

theorem push_mono : Monotone push := by
  intro r s h
  have hr := le_max_right r (0:ℝ)
  have hm := max_le_max h (le_refl (0:ℝ))
  exact mul_le_mul (mach_mono hr hm) hm hr (zero_le_one.trans (mach_one (le_max_right _ _)))

theorem push_continuous : Continuous push := by
  unfold push mach
  fun_prop

theorem heat_nonneg (r : ℝ) : 0 ≤ heat r := by
  have hp := push_nonneg r
  have hr := le_max_right r (0:ℝ)
  have hk : 0 ≤ (mach (max r 0))^2-1 := by nlinarith [mach_one hr]
  exact div_nonneg (mul_nonneg (mul_nonneg hp hr) hk) (by positivity)

theorem heat_strict {r : ℝ} (hr : 0 < r) : 0 < heat r := by
  unfold heat push
  rw [max_eq_left hr.le]
  have he := mach_strict hr
  have hs : 0 < mach r ^ 2 - 1 := by nlinarith
  exact div_pos (mul_pos (mul_pos (mul_pos (zero_lt_one.trans he) hr) hr) hs) (by positivity)

theorem closed {r : ℝ} (h : r ≤ 0) : push r = 0 ∧ heat r = 0 := by
  simp [heat,push,max_eq_right h]

end Kasumi.Reaction
end
#print axioms Kasumi.Reaction.mach_one
#print axioms Kasumi.Reaction.mach_eq
#print axioms Kasumi.Reaction.mach_strict
#print axioms Kasumi.Reaction.mach_mono
#print axioms Kasumi.Reaction.push_nonneg
#print axioms Kasumi.Reaction.push_mono
#print axioms Kasumi.Reaction.push_continuous
#print axioms Kasumi.Reaction.heat_nonneg
#print axioms Kasumi.Reaction.heat_strict
#print axioms Kasumi.Reaction.closed
