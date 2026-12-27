import InteractionContinuity

/-! The z flux has nonzero divergence even for scalar densities.
    In the energy flux the transport of z kinetic energy produces an extra term. -/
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


def expansion (e : EOS) (q : State V) : Kind → ℝ
  | .mass => q.ρ
  | .momentum k => q.ρ*(q.v k+q.v 2*(if k=2 then 1 else 0))
  | .energy => FrontHeat.E e q + FrontHeat.p e q + q.ρ*(q.v 2)^2
  | .internal => FrontHeat.U e q
  | .entropy => q.ρ*StiffPhase.s e (NormalTrace.localState Buried.right q)

set_option maxHeartbeats 900000 in
theorem rate_eq :
    zRate D B z L hL i m w t x =
      thin t * expansion (g L hL i) (value D B z w t x i) m := by
  cases m with
  | momentum k =>
    fin_cases k <;> simp [zRate,directional,slot,derivFlux,jets,fluxJet,frame,
      ShearLift.axis,ShearLift.yAxis,ShearLift.vec,planar,crossRate,expansion,
      PhaseAffine.dot,EulerRay.mass,NormalTrace.j,NormalTrace.u,Fin.sum_univ_three] <;> ring
  | _ =>
    simp [zRate,directional,slot,derivFlux,jets,fluxJet,frame,ShearLift.axis,ShearLift.yAxis,
      ShearLift.vec,planar,crossRate,expansion,PhaseAffine.dot,EulerRay.value,EulerRay.mass,
      EulerRay.kinetic,NormalTrace.j,NormalTrace.u,Fin.sum_univ_three,
      FrontHeat.p,FrontHeat.E,FrontHeat.U,g,StiffPhase.s,NormalTrace.localState,Jump.Gas.s]
    all_goals ring

variable {X : Type*} [TopologicalSpace X] {q : X → State V}

theorem exp_cont (hq : Varies q) (e : EOS) (m : Kind) :
    Continuous (fun y => expansion e (q y) m) := by
  cases m with
  | mass => exact hq.rho
  | momentum k => exact hq.rho.mul ((hq.velocity k).add ((hq.velocity 2).mul continuous_const))
  | energy =>
    exact ((energy_cont hq e).add (hq.pressure.sub continuous_const)).add
      (hq.rho.mul ((hq.velocity 2).pow 2))
  | internal => exact inner_cont hq e
  | entropy => exact hq.rho.mul (entropy_cont hq e Buried.right)

theorem z_rate_cont (P : FlowData) {t x z : X → ℝ} (hw : ContinuousLayer w)
    (ht : Continuous t) (hx : Continuous x) (hz : Continuous z) (i : I) (m : Kind) :
    Continuous fun y => zRate P.D P.B (z y) P.L P.hL i m w (t y) (x y) := by
  simp only [rate_eq]
  exact (continuous_thin.comp ht).mul (exp_cont (gas_cont P hw ht hx hz i) _ _)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.rate_eq
#print axioms Kasumi.Interaction.exp_cont
#print axioms Kasumi.Interaction.z_rate_cont
