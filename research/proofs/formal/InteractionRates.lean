import InteractionFlux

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

def derivFlux (n : Axis V) (e : EOS) (q : State V) (rr : Rates V) (dρ dP : ℝ) : Kind → ℝ
  | .mass => rr.dm
  | .momentum k => rr.dp k
  | .energy => rr.dE
  | .internal => EulerRay.value e n q rr
  | .entropy =>
      rr.dm * StiffPhase.s e (NormalTrace.localState Buried.right q) +
      EulerRay.mass n q * (e.cv*(dP/q.p-e.γ*(dρ/q.ρ)))

theorem differentiate {T : ℝ} {n : Axis V} {e : EOS} {q : ℝ → State V} {rr : Rates V} {dρ dP : ℝ}
    (hc : EulerRay.Along e n q T rr)
    (hr : HasDerivAt (fun z => (q z).ρ) dρ T)
    (hp : HasDerivAt (fun z => (q z).p) dP T) :
    HasDerivAt (fun z => stream n e (q z) m) (derivFlux n e (q T) rr dρ dP m) T := by
  cases m with
  | mass => exact hc.mass_eq
  | momentum k => exact hc.mom_eq k
  | energy => exact hc.energy_eq
  | internal => exact EulerRay.differentiate hc
  | entropy =>
    have hd := (hp.log (q T).pressure.ne').sub
      ((hr.log (q T).density.ne').const_mul e.γ)
    exact hc.mass_eq.mul (hd.const_mul e.cv)

def rhs (E : I → EOS) (q : I → State V) (u' : ℝ) (i : I) : Kind → ℝ
  | .mass => 0
  | .momentum k => -PhaseDrag.force (EulerRay.vel q) (autonomous q) i k
  | .energy =>
    PhaseDrag.heat (EulerRay.vel q) (autonomous q) i -
      PhaseDrag.lap Buried.mix (EulerRay.temp E q) i -
      PhaseAffine.dot (q i).v (PhaseDrag.force (EulerRay.vel q) (autonomous q) i)
  | .internal =>
    PhaseDrag.heat (EulerRay.vel q) (autonomous q) i -
      PhaseDrag.lap Buried.mix (EulerRay.temp E q) i - FrontHeat.p (E i) (q i)*u'
  | .entropy =>
    (PhaseDrag.heat (EulerRay.vel q) (autonomous q) i -
      PhaseDrag.lap Buried.mix (EulerRay.temp E q) i)/EulerRay.temp E q i


def directional (w : Fan.Field) (t x : ℝ) (o : Slots A) :=
  let q := value D B z w t x i
  derivFlux (slot (frame (planar D)) t o) (g L hL i) q
    (jets D B z w t x o i) (if o=none then -q.ρ*(w.base.ux t x+thin t) else 0)
      (if o=none then -q.p*thin t else 0) m

def zRate (w : Fan.Field) (t x : ℝ) :=
  directional D B z L hL i m w t x (some (some 1))

def current (w : Fan.Field) : Flow where
  U t x := stream (EulerRay.time V) (g L hL i) (value D B z w t x i) m
  F t x := stream (ray D) (g L hL i) (value D B z w t x i) m
  S t x := rhs (g L hL) (value D B z w t x) (w.base.ux t x+thin t) i m -
    zRate D B z L hL i m w t x

theorem t_flux (h : Fan.Local w t x) :
    HasDerivAt (fun u => (current D B z L hL i m w).U u x)
      (directional D B z L hL i m w t x none) t := by
  apply differentiate m (time_flux D B z w t x L hL h i)
  · convert ((h.base.density.mul (Buried.density_change h.allowed)).const_mul (j i)) using 1
    simp only [value,state,density,if_true]
    ring
  convert (((Buried.density_change h.allowed).const_mul w.base.p).const_mul (j i)) using 1
  simp only [value,state,pressure,if_true]
  ring

theorem x_flux (h : Fan.Local w t x) :
    HasDerivAt ((current D B z L hL i m w).F t)
      (directional D B z L hL i m w t x (some none)) x := by
  have hc := along_flux D B z w t x L hL h i
  rw [moving_axis] at hc
  simp only [directional,slot,moving_axis,if_false,reduceCtorEq]
  exact differentiate m hc (hasDerivAt_const _ _) (hasDerivAt_const _ _)

theorem z_flux :
    HasDerivAt (fun u => stream ((frame (planar D)).tangent 1) (g L hL i) (value D B u w t x i) m)
      (zRate D B z L hL i m w t x) z := by
  have hc := cross_flux D B z w t x L hL 1 i
  have h := differentiate m hc (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  have hd : HasDerivAt (fun y => y-z) 1 z := (hasDerivAt_id' z).sub_const _
  have he := h.comp_of_eq z hd (sub_self z).symm
  simpa [zRate,directional,slot,Fan.across,Function.comp_def,add_sub_cancel] using he

end Kasumi.Interaction
#print axioms Kasumi.Interaction.differentiate
#print axioms Kasumi.Interaction.t_flux
#print axioms Kasumi.Interaction.x_flux
#print axioms Kasumi.Interaction.z_flux
