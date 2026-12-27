import BuriedWeakStateFlux

/-! Use the existing directional derivatives of the conserved fluxes. Additional modes differentiate the internal-energy flux and the physical entropy flux. -/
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

def derivFlux (n : Axis V) (e : EOS) (q : State V) (rr : Rates V) (dρ : ℝ) : Kind → ℝ
  | .mass => rr.dm
  | .momentum k => rr.dp k
  | .energy => rr.dE
  | .internal => EulerRay.value e n q rr
  | .entropy =>
      rr.dm * StiffPhase.s e (NormalTrace.localState right q) +
      EulerRay.mass n q * (e.cv*(0-e.γ*(dρ/q.ρ)))

theorem differentiate {T : ℝ} {n : Axis V} {e : EOS} {q : ℝ → State V} {rr : Rates V} {dρ : ℝ}
    (hc : EulerRay.Along e n q T rr)
    (hr : HasDerivAt (fun z => (q z).ρ) dρ T)
    (hp : HasDerivAt (fun z => (q z).p) 0 T) :
    HasDerivAt (fun z => stream n e (q z) m) (derivFlux n e (q T) rr dρ m) T := by
  cases m with
  | mass => exact hc.mass_eq
  | momentum k => exact hc.mom_eq k
  | energy => exact hc.energy_eq
  | internal => exact EulerRay.differentiate hc
  | entropy =>
    have hd := (hp.log (q T).pressure.ne').sub
      ((hr.log (q T).density.ne').const_mul e.γ)
    simpa only [zero_div] using hc.mass_eq.mul (hd.const_mul e.cv)

def timeRate (w : Buried.Field) (t x : ℝ) :=
  derivFlux (EulerRay.time V) (g L hL i) (value D b z w t x i)
    (jets D b z w t x none i) (j i*(-w.ρ t*w.ux t x)) m

def spaceRate (w : Buried.Field) (t x : ℝ) :=
  derivFlux (ray D) (g L hL i) (value D b z w t x i)
    (jets D b z w t x (some none) i) 0 m

theorem t_flux (h : Local w t x) :
    HasDerivAt (fun u => (flow D b z L hL i m w).U u x)
      (timeRate D b z L hL i m w t x) t :=
  differentiate m (time_flux D b z w t x L hL h i) (h.density.const_mul (j i)) (hasDerivAt_const _ _)

theorem x_flux (h : Local w t x) :
    HasDerivAt ((flow D b z L hL i m w).F t)
      (spaceRate D b z L hL i m w t x) x := by
  have hc := along_flux D b z w t x L hL h i
  rw [moving_axis] at hc
  exact differentiate m hc (hasDerivAt_const _ _) (hasDerivAt_const _ _)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.differentiate
#print axioms Kasumi.BuriedWeak.t_flux
#print axioms Kasumi.BuriedWeak.x_flux
