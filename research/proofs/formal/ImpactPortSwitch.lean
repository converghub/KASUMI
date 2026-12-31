import ImpactPortPair

/-! Crossover of the one-sweep, one-step comparison. The derivative is already positive past one quarter. The small-step branch is certified by a rational bound. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def switch (h : ℝ) := (2+3*h+2*h^2)*Real.exp (2*h) - 2*(1+h)^4

theorem switch_identity (hh : 0 < h) :
    net h 1 1 * (Real.exp (2*h)-1) = h*switch h/(1+h)^4 := by
  rw [first_eq hh,Q,fractional hh,Relax.fraction,switch]
  field_simp
  ring

theorem switch_early (hh : 0 < h) (ht : h ≤ 1/4) : switch h < 0 := by
  have h₂ := pow_le_pow_left₀ hh.le ht 2
  have h₃ := pow_le_pow_left₀ hh.le ht 3
  have h₄ : 0 < 1-2*h-4*h^2-2*h^3 := by linarith only [ht,h₂,h₃]
  have bound := mul_le_mul_of_nonneg_left (rational_exp hh) (by positivity :
    0 ≤ 2+3*h+2*h^2)
  apply (mul_lt_mul_iff_of_pos_left (by linarith : 0 < 1-h)).mp
  unfold switch
  linarith only [bound,mul_pos (mul_pos hh (by positivity : 0 < 1+h)) h₄]

theorem switch_derivative (x : ℝ) : HasDerivAt switch
    ((7+10*x+4*x^2)*Real.exp (2*x)-8*(1+x)^3) x := by
  have d := hasDerivAt_id' x
  convert (((((d.const_mul 3).const_add 2).add ((d.pow 2).const_mul 2)).mul
    (d.const_mul 2).exp).sub (((d.const_add 1).pow 4).const_mul 2)) using 1
  ring

theorem switch_up : StrictMonoOn switch (Ici (1/4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (switch_derivative x).continuousAt.continuousWithinAt)
  intro x hx
  have ht : 1/4 ≤ x := interior_subset hx
  have hp : 0 < x := by linarith
  rw [(switch_derivative x).deriv]
  have ha := mul_le_mul_of_nonneg_left (quadratic_exp hp)
    (by positivity : 0 ≤ 7+10*x+4*x^2)
  have q (l : ℕ) := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) ht l
  linarith only [ha,q 2,q 3,q 4]

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.switch_identity
#print axioms Kasumi.Impact.Port.switch_early
#print axioms Kasumi.Impact.Port.switch_derivative
#print axioms Kasumi.Impact.Port.switch_up
