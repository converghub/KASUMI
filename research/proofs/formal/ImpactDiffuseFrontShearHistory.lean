import ImpactDiffuseFrontShearIntegral

/-!
The oriented time history of the integrated potential-vorticity source on any fixed
positive-area patch determines the signed physical vorticity flux. A passing pulse has one
strict sign in every positive-duration observation. A balanced pulse can instead have an
identically zero history.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

variable (D : Regime) (P : Waves) (b a c d e t : ℝ)

def aperture := (entropyRise D c - entropyRise D a) * (e-d)

def history :=
  if b ≤ t then ∫ y in box b t a c d e, potentialSource D P y
  else -(∫ y in box t b a c d e, potentialSource D P y)

theorem aperture_pos (ha : a < c) (hd : d < e) : 0 < aperture D a c d e :=
  mul_pos (sub_pos.mpr (increasing_rise D ha)) (sub_pos.mpr hd)

theorem history_formula (ha : a ≤ c) (hd : d ≤ e) :
    history D P b a c d e t =
      (frontVelocity D P t - frontVelocity D P b) * aperture D a c d e := by
  rw [history,aperture]
  split
  · exact box_source D P _ _ _ _ _ _ ‹_› ha hd
  rw [box_source D P _ _ _ _ _ _ (le_of_not_ge ‹_›) ha hd,←neg_mul,neg_sub]

theorem history_rate (ha : a ≤ c) (hd : d ≤ e) :
    deriv (history D P b a c d e) t =
      deriv (frontVelocity D P) t * aperture D a c d e := by
  rw [show history D P b a c d e = _ from
    funext (fun u => history_formula D P b a c d e u ha hd)]
  exact ((((frontVelocity_smooth D P).differentiable le_rfl t).hasDerivAt.sub_const
    (frontVelocity D P b)).mul_const _).deriv

theorem history_flux (ha : a < c) (hd : d < e) (j : Bool) (x : X) (hx : OnPlane D x) :
    deriv (history D P b a c d e) (x 0) / aperture D a c d e = throughput D P j x := by
  rw [history_rate D P _ _ _ _ _ _ ha.le hd.le,
    mul_div_cancel_right₀ _ (aperture_pos D _ _ _ _ ha hd).ne',passage_law D _ _ _ hx]

theorem history_balanced (β Ω ε : ℝ) :
    history D (balanced D β Ω ε) b a c d e t = 0 := by
  simp [history,potentialSource,show sourceWeight D (balanced D β Ω ε) (entropySlope D) =
    fun _ => 0 from funext (balanced_zero D β Ω ε)]

theorem pulse_velocity_rate (Ω ε : ℝ) (he : 0 < ε) :
    deriv (frontVelocity D (passing D b Ω ε)) t =
      slow D * (Ω * weight (argument D b (scale D Ω) ε t)) := by
  let x : X := ![t,D.speed*t,0,0]
  have hx : OnPlane D x := rfl
  have h := passage_input D b Ω ε false x hx
  rw [passage_law D _ _ _ hx,curl_input D _ _ _ _ he] at h
  exact h

theorem history_passing (ha : a < c) (hd : d < e) (β Ω ε : ℝ)
    (he : 0 < ε) (ho : Ω ≠ 0) :
    StrictMono (fun v => Ω * history D (passing D β Ω ε) b a c d e v) := by
  apply strictMono_of_deriv_pos
  intro v
  have hs : DifferentiableAt ℝ (history D (passing D β Ω ε) b a c d e) v := by
    rw [show history D (passing D β Ω ε) b a c d e = _ from
      funext (fun u => history_formula D _ b a c d e u ha.le hd.le)]
    exact (((frontVelocity_smooth D _).differentiable le_rfl v).sub_const _).mul_const _
  rw [(hs.hasDerivAt.const_mul Ω).deriv,history_rate D _ _ _ _ _ _ _ ha.le hd.le,
    pulse_velocity_rate D _ _ _ _ he]
  have hp := mul_pos (sq_pos_of_ne_zero ho) (mul_pos (slow_pos D)
    (mul_pos (window (argument D β (scale D Ω) ε v)).1 (aperture_pos D _ _ _ _ ha hd)))
  convert hp using 1
  ring

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.aperture_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.history_formula
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.history_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.history_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.history_balanced
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_velocity_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.history_passing
