import ImpactDiffuseFrontShearTraceData

/-!
A bounded smooth shear transition with a prescribed vorticity maximum. The strain and velocity
amplitudes can be taken arbitrarily small independently of the signed peak. This construction
makes no claim of uniformly bounded higher derivatives as the amplitude tends to zero.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (b Ω ε t : ℝ)

open Real

def gain := (D.m^2-D.k)*Ω/D.k

def argument := 2*gain D Ω/ε*(t-b)

def weight (u : ℝ) := 4*exp u / (exp u+1)^2

theorem window : 0 < weight t ∧ weight t ≤ 1 := by
  constructor
  · unfold weight
    positivity
  rw [weight,div_le_one (by positivity)]
  nlinarith only [sq_nonneg (exp t - 1)]

theorem peak : weight 0 = 1 := by norm_num [weight]

theorem strict_window (h : t ≠ 0) : weight t < 1 := by
  rw [weight,div_lt_one (by positivity)]
  have he : exp t ≠ 1 := fun hh => h (exp_injective (hh.trans exp_zero.symm))
  nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr he)]

def pulse : Signal where
  value u := ε/2 * ((exp (argument D b Ω ε u)-1)/(exp (argument D b Ω ε u)+1))
  regular := by
    have hx : ContDiff ℝ 1 (argument D b Ω ε) :=
      contDiff_const.mul (contDiff_id.sub contDiff_const)
    exact contDiff_const.mul ((hx.exp.sub contDiff_const).div (hx.exp.add contDiff_const)
      (fun u => (show 0 < exp (argument D b Ω ε u)+1 by positivity).ne'))

theorem pulse_center : (pulse D b Ω ε).value b = 0 := by simp [pulse,argument]

theorem pulse_bound (he : 0 < ε) : |(pulse D b Ω ε).value t| < ε/2 := by
  simp only [pulse]
  rw [abs_mul,abs_of_pos (half_pos he)]
  apply mul_lt_of_lt_one_right (half_pos he)
  have hp := exp_pos (argument D b Ω ε t)
  rw [abs_div,abs_of_pos (add_pos hp one_pos),div_lt_one (add_pos hp one_pos),abs_lt]
  constructor <;> linarith only [hp]

theorem pulse_rate (he : 0 < ε) :
    deriv (pulse D b Ω ε).value t = gain D Ω/2 * weight (argument D b Ω ε t) := by
  have hs : HasDerivAt (argument D b Ω ε) (2*gain D Ω/ε) t := by
    apply (((hasDerivAt_id' t).sub_const b).const_mul (2*gain D Ω/ε)).congr_deriv
    rw [mul_one]
  have hp : exp (argument D b Ω ε t) + 1 ≠ 0 := by positivity
  have hf := ((hs.exp.sub_const 1).div (hs.exp.add_const 1) hp).const_mul (ε/2)
  refine hf.deriv.trans ?_
  rw [weight]
  field_simp
  ring

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.window
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.peak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.strict_window
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_center
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_rate
