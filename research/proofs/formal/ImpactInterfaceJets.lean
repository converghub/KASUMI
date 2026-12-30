import ImpactInterfaceCaloric

/-! Both traces can have the same full matrix of second caloric
derivatives. Each derivative is taken with the other coordinate fixed.
The entropy coordinate itself is not part of these measurements. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled

structure SecondOrder (U : Caloric) (τ s T : ℝ) : Prop where
  entropy : HasDerivAt (deriv (U.U τ)) T s
  bulk : HasDerivAt (deriv (fun y => U.U y s)) 0 τ
  heating : HasDerivAt (fun y => deriv (U.U y) s) 0 τ
  coupling : HasDerivAt (fun a => deriv (fun y => U.U y a) τ) 0 s

variable (A : Crystal)

theorem temperature_deriv (d z τ s : ℝ) :
    HasDerivAt ((modified A d z).U τ) (Real.exp (s + shift d z τ)) s := by
  apply (((hasDerivAt_id' s).add_const (shift d z τ)).exp.add_const
    (A.p * (1-τ))).congr_deriv
  rw [mul_one]

theorem volume_deriv (d z τ s : ℝ) :
    HasDerivAt (fun y => (modified A d z).U y s)
      (Real.exp (s + shift d z τ) * shiftSlope d z τ - A.p) τ := by
  apply ((((shift_derivative d z τ).const_add s).exp).add
    (((hasDerivAt_id' τ).const_sub 1).const_mul A.p)).congr_deriv
  ring

theorem modified_second {d : ℝ} (hd : 0 < d) (z : ℝ)
    {δ : ℝ} (hδ : δ = 0 ∨ δ = d) :
    SecondOrder (modified A d z) (1-δ) (specificEntropy A δ - shift d z (1-δ))
      (temperature A δ) := by
  let s := specificEntropy A δ - shift d z (1-δ)
  have ht : Real.exp (s + shift d z (1-δ)) = temperature A δ := by
    rw [show s + shift d z (1-δ) = specificEntropy A δ from sub_add_cancel _ _]
    exact Real.exp_log (temperature_pos A δ)
  have hs : shiftSlope d z (1-δ) = 0 := (shift_derivative d z _).unique (shift_flat hd z hδ)
  have he := ((shift_flat hd z hδ).const_add s).exp
  have hv := slope_flat hd z hδ
  have dT (τ r : ℝ) := (temperature_deriv A d z τ r).deriv
  have dV (τ r : ℝ) := (volume_deriv A d z τ r).deriv
  constructor
  · rw [show deriv ((modified A d z).U (1-δ)) = fun r => Real.exp (r + shift d z (1-δ))
      from funext (dT (1-δ))]
    apply ((hasDerivAt_id' s).add_const (shift d z (1-δ))).exp.congr_deriv
    rw [mul_one,ht]
  · rw [show deriv (fun y => (modified A d z).U y s) =
        fun y => Real.exp (s + shift d z y) * shiftSlope d z y - A.p from funext fun y => dV y s]
    apply ((he.mul hv).sub_const A.p).congr_deriv
    simp only [mul_zero,zero_mul,add_zero]
  · simp only [dT]
    exact he.congr_deriv (mul_zero _)
  simp only [dV,hs,mul_zero]
  exact hasDerivAt_const _ _

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.temperature_deriv
#print axioms Kasumi.Impact.Interface.volume_deriv
#print axioms Kasumi.Impact.Interface.modified_second
