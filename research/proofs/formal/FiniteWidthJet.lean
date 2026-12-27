import FiniteWidthMirror

/-! A few exact boundary derivatives from the three term recurrence. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Polynomial.Chebyshev

theorem target_recurrence (n : ℕ) (r : ℝ) :
    target (n+2) r = (C 2-C (4*r)*X)*target (n+1) r-target n r := by
  apply Polynomial.funext
  intro x
  simp only [target,value_zoom,mirror,sign_next,eval_mul,eval_sub,eval_C,eval_X,
    Optic.Lobe.wave]
  ring

theorem target_start (r : ℝ) : target 0 r=1 := by
  apply Polynomial.funext
  intro x
  simp [target,value_zoom,mirror,sign,Optic.Lobe.wave]

theorem target_linear (r : ℝ) : target 1 r=1-C (2*r)*X := by
  apply Polynomial.funext
  intro x
  simp [target,value_zoom,mirror,sign,Optic.Lobe.wave]
  ring

theorem left_rate (n : ℕ) (r : ℝ) :
    (derivative (target n r)).eval 0= -2*(n:ℝ)^2*r := by
  induction n using Nat.twoStepInduction with
  | zero => simp [target_start]
  | one => simp [target_linear]
  | more n h₁ h₂ =>
    rw [target_recurrence]
    simp only [derivative_sub,derivative_mul,derivative_C,derivative_X,eval_sub,eval_mul,
      eval_add,eval_C,eval_zero,eval_one,eval_X,target_zero,h₁,h₂]
    push_cast;ring

theorem left_acceleration (n : ℕ) (r : ℝ) :
    (derivative (derivative (target n r))).eval 0 =
      4*(n:ℝ)^2*((n:ℝ)^2-1)*r^2/3 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [target_start]
  | one => simp [target_linear]
  | more n h₁ h₂ =>
    rw [target_recurrence]
    simp only [derivative_sub,derivative_add,derivative_mul,derivative_C,derivative_X,
      derivative_one,derivative_zero,eval_sub,eval_add,eval_mul,eval_C,eval_zero,eval_one,
      eval_X,target_zero,left_rate,h₁,h₂]
    push_cast;ring

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_recurrence
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_start
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_linear
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.left_rate
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.left_acceleration
