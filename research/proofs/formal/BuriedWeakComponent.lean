import BuriedWeakSmooth

/-! All five conservative components per phase, plus internal energy and physical entropy. The flux is linear in the space-time covector. -/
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

inductive Kind
  | mass
  | momentum (k : V)
  | energy
  | internal
  | entropy

def conservative : Kind → Prop
  | .mass | .momentum _ | .energy => True
  | _ => False

def ray (D : ℝ) : Axis V := ⟨right,D⟩
def stream (n : Axis V) (e : EOS) (q : State V) : Kind → ℝ
  | .mass => EulerRay.mass n q
  | .momentum k => EulerRay.mom e n q k
  | .energy => EulerRay.total e n q
  | .internal => EulerRay.inside e n q
  | .entropy => FrontHeat.entropyFlux e n.ν n.D q

def source (E : I → EOS) (q : I → State V) (u' : ℝ) (i : I) : Kind → ℝ
  | .mass => 0
  | .momentum k => -PhaseDrag.force (EulerRay.vel q) (link q) i k
  | .energy =>
    PhaseDrag.heat (EulerRay.vel q) (link q) i -
      PhaseDrag.lap mix (EulerRay.temp E q) i -
      PhaseAffine.dot (q i).v (PhaseDrag.force (EulerRay.vel q) (link q) i)
  | .internal =>
    PhaseDrag.heat (EulerRay.vel q) (link q) i -
      PhaseDrag.lap mix (EulerRay.temp E q) i - FrontHeat.p (E i) (q i)*u'
  | .entropy =>
    (PhaseDrag.heat (EulerRay.vel q) (link q) i -
      PhaseDrag.lap mix (EulerRay.temp E q) i)/EulerRay.temp E q i

def flow (D : ℝ) (b : ℝ → ℝ) (z : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (i : I) (m : Kind) (w : Buried.Field) : Flow where
  U t x := stream (EulerRay.time V) (g L hL i) (value D b z w t x i) m
  F t x := stream (ray D) (g L hL i) (value D b z w t x i) m
  S t x := source (g L hL) (value D b z w t x) (w.ux t x) i m

variable (D : ℝ) (e : EOS) (q : State V) (m : Kind)

theorem moving_axis (t : ℝ) :
    MovingPatch.normal (frame (planar D)) t = ray D := by
  simp [MovingPatch.normal,frame,planar,ShearLift.vec,SlipLink.n,ray,right]

theorem right_projection : NormalTrace.u right q = q.v 0 := by
  simp [NormalTrace.u,right,Fin.sum_univ_three]

theorem trace_time : stream (EulerRay.time V) e q m =
    match m with
    | .mass => q.ρ
    | .momentum k => q.ρ*q.v k
    | .energy => FrontHeat.E e q
    | .internal => FrontHeat.U e q
    | .entropy => q.ρ*StiffPhase.s e (NormalTrace.localState right q) := by
  cases m <;>
    simp [stream,EulerRay.time,EulerRay.mass,EulerRay.mom,EulerRay.total,
      EulerRay.inside,FrontHeat.flux,FrontHeat.entropyFlux,NormalTrace.j,NormalTrace.u,
      StiffPhase.s,NormalTrace.localState,Jump.Gas.s]

theorem lab_flux : stream (ray D) e q m + D*stream (EulerRay.time V) e q m =
    stream (ray 0) e q m := by
  rw [trace_time]
  cases m <;> simp only [stream,EulerRay.mass,EulerRay.mom,EulerRay.total,
    EulerRay.inside,FrontHeat.flux,FrontHeat.entropyFlux,ray,NormalTrace.j] <;> ring

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.moving_axis
#print axioms Kasumi.BuriedWeak.right_projection
#print axioms Kasumi.BuriedWeak.trace_time
#print axioms Kasumi.BuriedWeak.lab_flux
