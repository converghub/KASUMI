import BuriedWeakGlobal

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
variable {X : Type*} [TopologicalSpace X]

structure Varies (q : X → State V) : Prop where
  rho : Continuous fun y => (q y).ρ
  pressure : Continuous fun y => (q y).p
  velocity : ∀ k, Continuous fun y => (q y).v k

variable {q : X → State V} (hq : Varies q)
include hq

theorem projection_cont (ν : V → ℝ) :
    Continuous fun y => NormalTrace.u ν (q y) :=
  continuous_finset_sum _ fun k _ => continuous_const.mul (hq.velocity k)

theorem kinetic_cont :
    Continuous fun y => ∑ k, (q y).v k^2 :=
  continuous_finset_sum _ fun k _ => (hq.velocity k).pow 2

theorem inner_cont (e : EOS) : Continuous fun y => FrontHeat.U e (q y) :=
  ((hq.pressure.div_const _).add continuous_const).add (hq.rho.mul continuous_const)

theorem energy_cont (e : EOS) : Continuous fun y => FrontHeat.E e (q y) :=
  (inner_cont hq e).add ((hq.rho.mul (kinetic_cont hq)).div_const _)

theorem entropy_cont (e : EOS) (ν : V → ℝ) :
    Continuous fun y => StiffPhase.s e (NormalTrace.localState ν (q y)) :=
  continuous_const.mul ((hq.pressure.log (fun y => (q y).pressure.ne')).sub
    (continuous_const.mul (hq.rho.log (fun y => (q y).density.ne'))))

theorem stream_cont (n : Axis V) (e : EOS) (m : Kind) :
    Continuous fun y => stream n e (q y) m := by
  have hu := projection_cont hq n.ν
  have hv := hu.sub (continuous_const (y:=n.D))
  have hm := hq.rho.mul hv
  have hp := hq.pressure.sub (continuous_const (y:=e.pInf))
  cases m with
  | mass => exact hm
  | momentum k => exact (hm.mul (hq.velocity k)).add (hp.mul continuous_const)
  | energy => exact (hv.mul (energy_cont hq e)).add (hp.mul hu)
  | internal => exact hv.mul (inner_cont hq e)
  | entropy => exact hm.mul (entropy_cont hq e n.ν)

omit hq
variable {P : Setup} {t x z : X → ℝ} (hc : Continuous P.b) (hw : Global w)
    (ht : Continuous t) (hx : Continuous x) (hz : Continuous z)
include hc hw ht hx hz

theorem varies (i : I) :
    Varies (fun y => value P.D P.b (z y) w (t y) (x y) i) := by
  refine ⟨continuous_const.mul (hw.rho.comp ht),continuous_const,?_⟩
  intro k
  fin_cases k
  · exact continuous_const.add (hw.norm.comp (ht.prodMk hx))
  · exact ((hc.comp hz).add (hw.shear.comp (ht.prodMk hx))).add
      (continuous_const.mul (hw.slip.comp ht))
  exact continuous_const

theorem flux_cont (n : Axis V) (i : I) (m : Kind) :
    Continuous fun y => stream n (g P.L P.hL i) (value P.D P.b (z y) w (t y) (x y) i) m :=
  stream_cont (varies hc hw ht hx hz i) n _ m

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.projection_cont
#print axioms Kasumi.BuriedWeak.kinetic_cont
#print axioms Kasumi.BuriedWeak.inner_cont
#print axioms Kasumi.BuriedWeak.energy_cont
#print axioms Kasumi.BuriedWeak.entropy_cont
#print axioms Kasumi.BuriedWeak.stream_cont
#print axioms Kasumi.BuriedWeak.varies
#print axioms Kasumi.BuriedWeak.flux_cont
