import BuriedWeakShock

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

def fixed (x : ℝ) : Wall := ⟨fun _ => x,0,fun t => hasDerivAt_const t x⟩
def shock (a : Range) (p : ℝ) : Wall := ⟨core a p,speed p,fun t => by
  rw [show core a p=fun u => core a p 0+speed p*u from funext (expansion a p)]
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (speed p)).const_add (core a p 0)⟩
def contact (a : Range) (p : ℝ) : Wall := ⟨meet a p,-1,fun t => by
  exact (hasDerivAt_id' t).const_sub _⟩
def movingEdge : Wall := ⟨outer,-1,fun t => (hasDerivAt_id' t).const_sub 1⟩

theorem ordered (h : Admits a p) (ht : t ∈ times a) :
    (fixed 0).pos t < (shock a p).pos t ∧
    (shock a p).pos t < (contact a p).pos t ∧
    (contact a p).pos t < movingEdge.pos t ∧ movingEdge.pos t < (fixed 2).pos t :=
  partition h ht

variable (D r : ℝ) (e : EOS) (q : State V) (m : Kind)
theorem inward_projection : NormalTrace.u (inward r) q = -r*q.v 0 := by
  simp [NormalTrace.u,inward,Fin.sum_univ_three]

theorem shock_rate (p : ℝ) :
    r*stream (ray D) e q m-speed p*stream (EulerRay.time V) e q m =
      -stream (normalIn D r p) e q m := by
  rw [trace_time]
  cases m with
  | momentum k =>
    fin_cases k <;>
      simp [stream,EulerRay.mom,EulerRay.mass,normalIn,inward,wave,ray,right,
        NormalTrace.j,NormalTrace.u,Fin.sum_univ_three] <;> ring
  | _ =>
    simp only [stream,EulerRay.mass,EulerRay.total,EulerRay.inside,FrontHeat.flux,
      FrontHeat.entropyFlux,StiffPhase.s,Jump.Gas.s,NormalTrace.localState,normalIn,
      ray,wave,NormalTrace.j,right_projection,inward_projection]
    ring

theorem contact_rate (hr : r^2=1) :
    r*stream (ray D) e q m-(-1)*stream (EulerRay.time V) e q m =
      r*stream (ray (D-r)) e q m := by
  have ha := lab_flux D e q m
  have hb := lab_flux (D-r) e q m
  linear_combination r*ha-r*hb-stream (EulerRay.time V) e q m*hr

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.ordered
#print axioms Kasumi.BuriedWeak.inward_projection
#print axioms Kasumi.BuriedWeak.shock_rate
#print axioms Kasumi.BuriedWeak.contact_rate
