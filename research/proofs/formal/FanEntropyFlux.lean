import FanPhysicalFlux

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedWeak (Test4 Event Cross Rect Wall τ ex ey ez partialAt test_cont derivative_cont
  twoD lab weak_strip across_sub across_add across_interval across_moving across_eq
  ray yAxis zAxis stream Kind times fixed shock contact movingEdge)
open EulerRay (Axis)
open StiffPhase (EOS)
local notation "rectI" => BuriedWeak.across

open MovingPatch (Slots slot)
open EulerRay (vel temp Rates)
open PhaseDrag (heat lap force)
variable (D B z : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)
variable {w : Field} {t x : ℝ}

theorem entropy_transfer (he : Recovered w t) (h : Local w t x) :
    production (g L hL) (value D B z w t x) (w.base.ux t x+thin t) i .entropy =
      (value D B z w t x i).ρ*(2*w.base.ux t x+thin t) := by
  rw [production,recovers D B z w t x he,value,heat_share,conduction,thermal]
  simp only [state,sub_zero]
  have hp := pressure_pos w t
  rw [div_div_eq_mul_div,div_eq_iff hp.ne']
  have hw := h.work
  unfold dragK at hw
  linear_combination -(j i*density w t/2)*hw

theorem entropy_net :
    ∑ o, fluxEntry D B z L hL i .entropy w t x o =
      (value D B z w t x i).ρ*(2*w.base.ux t x+thin t) := by
  simp only [fluxEntry,fluxDiff,Finset.sum_add_distrib,←Finset.sum_mul,net_mass,zero_mul,zero_add]
  simp only [Fintype.sum_option,slot,EulerRay.time,if_true,reduceCtorEq,if_false,
    zero_div,mul_zero,sub_zero,Finset.sum_const_zero,add_zero]
  simp only [EulerRay.mass,NormalTrace.j,NormalTrace.u,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,sub_neg_eq_add,zero_add,mul_one,g]
  have hp := (value D B z w t x i).pressure
  have hr := (value D B z w t x i).density
  field_simp
  ring

theorem entropy_regular_pos (he : Recovered w t) (h : Local w t x) :
    0 < production (g L hL) (value D B z w t x) (w.base.ux t x+thin t) i .entropy := by
  rw [production,recovers D B z w t x he,value,heat_share,conduction,thermal,sub_zero]
  exact div_pos (div_pos (mul_pos (mul_pos (SlipShock.j_pos i) (dragK_pos w t x)) h.active)
    (by norm_num)) (div_pos (pressure_pos w t) (density_pos w t))

theorem strong_net (he : Recovered w t) (h : Local w t x) :
    ∑ o, fluxEntry D B z L hL i m w t x o =
      production (g L hL) (value D B z w t x) (w.base.ux t x+thin t) i m := by
  have hp := (autonomous_derivatives D B z w t x L hL he h).pde
  cases m with
  | mass => exact hp.mass_eq i
  | momentum k => exact hp.mom_eq i k
  | energy => exact hp.energy_eq i
  | internal =>
    have hx := EulerRay.local_balance hp i
    simp only [physical,patch,divergence] at hx
    exact hx
  | entropy => rw [entropy_net,entropy_transfer D B z L hL i he h]

end Kasumi.Fan
#print axioms Kasumi.Fan.entropy_transfer
#print axioms Kasumi.Fan.entropy_net
#print axioms Kasumi.Fan.entropy_regular_pos
#print axioms Kasumi.Fan.strong_net
