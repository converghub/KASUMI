import FanCurrent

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

structure SmoothValue (q : Event → State V) : Prop where
  rho : ContDiff ℝ 1 (fun y => (q y).ρ)
  pressure : ContDiff ℝ 1 (fun y => (q y).p)
  velocity : ∀ k, ContDiff ℝ 1 (fun y => (q y).v k)

variable {q : Event → State V} (hq : SmoothValue q)
include hq

theorem projection_C1 (ν : V → ℝ) :
    ContDiff ℝ 1 (fun y => NormalTrace.u ν (q y)) :=
  ContDiff.sum fun k _ => contDiff_const.mul (hq.velocity k)

theorem kinetic_C1 : ContDiff ℝ 1 (fun y => ∑ k, (q y).v k^2) :=
  ContDiff.sum fun k _ => (hq.velocity k).pow 2

theorem inner_C1 (e : EOS) : ContDiff ℝ 1 (fun y => FrontHeat.U e (q y)) :=
  ((hq.pressure.div_const _).add contDiff_const).add (hq.rho.mul contDiff_const)

theorem energy_C1 (e : EOS) : ContDiff ℝ 1 (fun y => FrontHeat.E e (q y)) :=
  (inner_C1 hq e).add ((hq.rho.mul (kinetic_C1 hq)).div_const _)

theorem entropy_C1 (e : EOS) (ν : V → ℝ) :
    ContDiff ℝ 1 (fun y => StiffPhase.s e (NormalTrace.localState ν (q y))) :=
  contDiff_const.mul ((hq.pressure.log (fun y => (q y).pressure.ne')).sub
    (contDiff_const.mul (hq.rho.log (fun y => (q y).density.ne'))))

theorem stream_C1 (n : Axis V) (e : EOS) (m : Kind) :
    ContDiff ℝ 1 (fun y => stream n e (q y) m) := by
  have hu := projection_C1 hq n.ν
  have hv := hu.sub (contDiff_const (c:=n.D))
  have hm := hq.rho.mul hv
  have hp := hq.pressure.sub (contDiff_const (c:=e.pInf))
  cases m with
  | mass => exact hm
  | momentum k => exact (hm.mul (hq.velocity k)).add (hp.mul contDiff_const)
  | energy => exact (hv.mul (energy_C1 hq e)).add (hp.mul hu)
  | internal => exact hv.mul (inner_C1 hq e)
  | entropy => exact hm.mul (entropy_C1 hq e n.ν)

def fluxChart (D : ℝ) (n : EOS) (m : Kind) (q : Event → State V) (h : SmoothValue q) :
    Current :=
  ⟨⟨_,stream_C1 h (EulerRay.time V) n m⟩,⟨_,stream_C1 h (ray D) n m⟩,
   ⟨_,stream_C1 h BuriedWeak.yAxis n m⟩,⟨_,stream_C1 h BuriedWeak.zAxis n m⟩⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.projection_C1
#print axioms Kasumi.Fan.kinetic_C1
#print axioms Kasumi.Fan.inner_C1
#print axioms Kasumi.Fan.energy_C1
#print axioms Kasumi.Fan.entropy_C1
#print axioms Kasumi.Fan.stream_C1
