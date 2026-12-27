import BuriedWeakDerivative

/-! The two transverse flux derivatives vanish, even with transverse shear. The source follows from the existing coupled PDE and the work condition, also for the entropy mode. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable (D : ℝ) (b : ℝ → ℝ) (z : ℝ)
  (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)

open MovingPatch (slot Slots)
def directional (w : Buried.Field) (t x : ℝ) (o : Slots A) :=
  derivFlux (slot (frame (planar D)) t o) (g L hL i) (value D b z w t x i)
    (jets D b z w t x o i) (if o=none then j i*(-w.ρ t*w.ux t x) else 0) m

theorem zero_vec (k : V) : (![0,0,0] : V → ℝ) k = 0 := by fin_cases k <;> rfl

set_option maxHeartbeats 600000 in
theorem side_zero (k : A) : directional D b z L hL i m w t x (some (some k)) = 0 := by
  cases m <;> fin_cases k <;>
    simp [zero_vec,directional,derivFlux,jets,slot,fluxJet,value,state,PhaseAffine.dot,Fin.sum_univ_three,
      crossRate,frame,ShearLift.axis,ShearLift.yAxis,ShearLift.vec,planar,EulerRay.value,
      EulerRay.mass,NormalTrace.j,NormalTrace.u]

theorem two_directions :
    timeRate D b z L hL i m w t x + spaceRate D b z L hL i m w t x =
    ∑ o, directional D b z L hL i m w t x o := by
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [side_zero,Finset.sum_const_zero,add_zero]
  simp [directional,timeRate,spaceRate,slot,moving_axis]

theorem entropy_source (h : Local w t x) :
    source (g L hL) (value D b z w t x) (w.ux t x) i .entropy =
    2*(value D b z w t x i).ρ*w.ux t x := by
  rw [source,value,heat_share,conduction,thermal]
  simp only [state,sub_zero]
  have hp := w.pressure
  have hr := w.density t
  rw [div_div_eq_mul_div,div_eq_iff hp.ne']
  linear_combination -(j i*w.ρ t/2)*h.work

theorem entropy_derivative (h : Local w t x) :
    timeRate D b z L hL i .entropy w t x + spaceRate D b z L hL i .entropy w t x =
    source (g L hL) (value D b z w t x) (w.ux t x) i .entropy := by
  have hm := two_directions (w:=w) (t:=t) (x:=x) D b z L hL i .mass
  simp only [directional,derivFlux,net_mass,timeRate,spaceRate] at hm
  rw [entropy_source D b z L hL i h]
  simp only [timeRate,spaceRate,derivFlux,zero_div,mul_zero,sub_zero,add_zero,←add_mul,
    EulerRay.mass,EulerRay.time,NormalTrace.j,NormalTrace.u,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,sub_neg_eq_add,zero_add,mul_one]
  rw [add_right_comm,←add_mul,hm,zero_mul,zero_add]
  simp only [value,state,g]
  have hi := SlipShock.j_pos i
  have hr := w.density t
  field_simp
  ring

theorem strong_form (h : Local w t x) :
    timeRate D b z L hL i m w t x + spaceRate D b z L hL i m w t x =
    source (g L hL) (value D b z w t x) (w.ux t x) i m := by
  have hp := equations D b z w t x L hL h
  cases m with
  | mass =>
    rw [two_directions]
    exact hp.mass_eq i
  | momentum k =>
    rw [two_directions]
    exact hp.mom_eq i k
  | energy =>
    rw [two_directions]
    exact hp.energy_eq i
  | internal =>
    rw [two_directions]
    have hx := EulerRay.local_balance hp i
    rw [divergence] at hx
    exact hx
  | entropy => exact entropy_derivative D b z L hL i h

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.zero_vec
#print axioms Kasumi.BuriedWeak.side_zero
#print axioms Kasumi.BuriedWeak.two_directions
#print axioms Kasumi.BuriedWeak.entropy_source
#print axioms Kasumi.BuriedWeak.entropy_derivative
#print axioms Kasumi.BuriedWeak.strong_form
