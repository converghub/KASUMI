import InteractionRates
import InteractionReady

/-! The normal balance keeps the full z-flux derivative.
    Entropy includes the pressure derivative and the two expansion rates. -/
noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t x : ℝ} {w : Fan.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)
open MovingPatch (slot Slots)
variable (D B z : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)

theorem y_zero : directional D B z L hL i m w t x (some (some 0)) = 0 := by
  have hc := cross_flux D B z w t x L hL 0 i
  have h := differentiate m hc (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  simp only [Fan.across,if_true] at h
  simpa [directional,slot] using h.unique (hasDerivAt_const _ _)

theorem three_directions :
    directional D B z L hL i m w t x none + directional D B z L hL i m w t x (some none)
      + zRate D B z L hL i m w t x = ∑ o, directional D B z L hL i m w t x o := by
  simp only [Fintype.sum_option,Fin.sum_univ_two,y_zero,zero_add,zRate,add_assoc]

theorem entropy_source (h : Fan.Local w t x) (he : Recovered w t) :
    rhs (g L hL) (value D B z w t x) (w.base.ux t x+thin t) i .entropy =
    (value D B z w t x i).ρ*(2*w.base.ux t x+thin t) := by
  rw [rhs,recovers _ _ _ _ _ _ he,value,heat_share,conduction,thermal]
  simp only [state,sub_zero]
  have hp := pressure_pos w t
  rw [div_div_eq_mul_div,div_eq_iff hp.ne']
  have e := h.work
  unfold dragK at e
  linear_combination -(j i*density w t/2)*e

theorem entropy_derivative :
    ∑ o, directional D B z L hL i .entropy w t x o =
      (value D B z w t x i).ρ*(2*w.base.ux t x+thin t) := by
  simp only [directional,derivFlux,Finset.sum_add_distrib,← Finset.sum_mul,net_mass,
    zero_mul,zero_add]
  simp only [Fintype.sum_option,Fin.sum_univ_two,reduceCtorEq,if_false,
    zero_div,mul_zero,sub_zero,add_zero,if_true,slot,EulerRay.mass,EulerRay.time,
    NormalTrace.j,NormalTrace.u,Pi.zero_apply,Finset.sum_const_zero,sub_neg_eq_add,
    mul_one,g]
  have hp := (value D B z w t x i).pressure
  have hr := (value D B z w t x i).density
  field_simp
  ring

theorem net_rhs (h : Fan.Local w t x) (he : Recovered w t) :
    ∑ o, directional D B z L hL i m w t x o =
      rhs (g L hL) (value D B z w t x) (w.base.ux t x+thin t) i m := by
  have hp := (autonomous_derivatives D B z w t x L hL he h).pde
  cases m with
  | mass => exact hp.mass_eq i
  | momentum k => exact hp.mom_eq i k
  | energy => exact hp.energy_eq i
  | internal =>
    have hx := EulerRay.local_balance hp i
    simp only [physical,patch,divergence] at hx
    exact hx
  | entropy => rw [entropy_derivative,entropy_source D B z L hL i h he]

theorem strong_form (h : Fan.Local w t x) (he : Recovered w t) :
    directional D B z L hL i m w t x none + directional D B z L hL i m w t x (some none) =
      (current D B z L hL i m w).S t x := by
  apply eq_sub_of_add_eq
  rw [three_directions,net_rhs D B z L hL i m h he]

theorem layer_solves (hw : RegularLayer a w) :
    Solves (times a) (current D B z L hL i m w) := by
  obtain ⟨R,hR⟩ := gas_jet hw D B z i
  have hr (t x : ℝ) : 0 < R.rho.val t x := (hR t x).1.symm ▸ (value D B z w t x i).density
  have hp (t x : ℝ) : 0 < R.P.val t x := (hR t x).2.1.symm ▸ (value D B z w t x i).pressure
  let A := streamJet (EulerRay.time V) (g L hL i) R hr hp m
  let C := streamJet (ray D) (g L hL i) R hr hp m
  have hA : A.val = (current D B z L hL i m w).U := by
    funext t x
    exact stream_val _ _ (t:=t) (x:=x) hR hr hp m
  have hC : C.val = (current D B z L hL i m w).F := by
    funext t x
    exact stream_val _ _ (t:=t) (x:=x) hR hr hp m
  refine ⟨A,C,hA,hC,?_⟩
  intro t ht x
  have he := hw.solves t ht x
  have ha := along_t A ht x
  have hc := along_x C ht x
  rw [hA] at ha
  rw [hC] at hc
  rw [ha.unique (t_flux D B z L hL i m he),hc.unique (x_flux D B z L hL i m he)]
  exact strong_form D B z L hL i m he (hw.recovery t ht)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.y_zero
#print axioms Kasumi.Interaction.three_directions
#print axioms Kasumi.Interaction.entropy_source
#print axioms Kasumi.Interaction.entropy_derivative
#print axioms Kasumi.Interaction.net_rhs
#print axioms Kasumi.Interaction.strong_form
#print axioms Kasumi.Interaction.layer_solves
