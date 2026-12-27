import FanSlab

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

def production (E : I → EOS) (q : I → State V) (u' : ℝ) (i : I) : Kind → ℝ
  | .mass => 0
  | .momentum k => -force (vel q) (autonomous q) i k
  | .energy =>
    heat (vel q) (autonomous q) i - lap Buried.mix (temp E q) i -
      PhaseAffine.dot (q i).v (force (vel q) (autonomous q) i)
  | .internal =>
    heat (vel q) (autonomous q) i - lap Buried.mix (temp E q) i - FrontHeat.p (E i) (q i)*u'
  | .entropy =>
    (heat (vel q) (autonomous q) i - lap Buried.mix (temp E q) i)/temp E q i

def flowOn (w : Field) : FluxEval where
  U e := stream (EulerRay.time V) (g L hL i) (value D B e.2.2 w e.1.1 e.1.2 i) m
  F e := stream (ray D) (g L hL i) (value D B e.2.2 w e.1.1 e.1.2 i) m
  Y e := stream BuriedWeak.yAxis (g L hL i) (value D B e.2.2 w e.1.1 e.1.2 i) m
  Z e := stream BuriedWeak.zAxis (g L hL i) (value D B e.2.2 w e.1.1 e.1.2 i) m
  rhs e := production (g L hL) (value D B e.2.2 w e.1.1 e.1.2)
    (w.base.ux e.1.1 e.1.2+thin e.1.1) i m

def fluxDiff (n : Axis V) (e : EOS) (q : State V) (rr : Rates V) (dρ dP : ℝ) : Kind → ℝ
  | .mass => rr.dm
  | .momentum k => rr.dp k
  | .energy => rr.dE
  | .internal => EulerRay.value e n q rr
  | .entropy =>
    rr.dm * StiffPhase.s e (NormalTrace.localState Buried.right q) +
      EulerRay.mass n q * (e.cv*(dP/q.p-e.γ*(dρ/q.ρ)))

def fluxEntry (w : Field) (t x : ℝ) (o : Slots A) :=
  let q := value D B z w t x i
  fluxDiff (slot (frame (planar D)) t o) (g L hL i) q (jets D B z w t x o i)
    (if o=none then -q.ρ*(w.base.ux t x+thin t) else 0) (if o=none then -q.p*thin t else 0) m

theorem differentiate_stream {T : ℝ} {n : Axis V} {e : EOS} {q : ℝ → State V} {rr : Rates V}
    {dρ dP : ℝ} (hc : EulerRay.Along e n q T rr)
    (hr : HasDerivAt (fun z => (q z).ρ) dρ T)
    (hp : HasDerivAt (fun z => (q z).p) dP T) :
    HasDerivAt (fun z => stream n e (q z) m) (fluxDiff n e (q T) rr dρ dP m) T := by
  cases m with
  | mass => exact hc.mass_eq
  | momentum k => exact hc.mom_eq k
  | energy => exact hc.energy_eq
  | internal => exact EulerRay.differentiate hc
  | entropy =>
    exact hc.mass_eq.mul (((hp.log (q T).pressure.ne').sub
      ((hr.log (q T).density.ne').const_mul e.γ)).const_mul e.cv)

end Kasumi.Fan
#print axioms Kasumi.Fan.differentiate_stream
