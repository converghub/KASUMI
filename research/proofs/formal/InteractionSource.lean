import InteractionContinuity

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

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

variable {X : Type*} [TopologicalSpace X] {q : X → I → State V}
  (hq : ∀ i, Varies fun y => q y i)

include hq

theorem dist_cont (i k : I) :
    Continuous fun y => PhaseDrag.dist2 (EulerRay.vel (q y)) i k :=
  continuous_finset_sum _ fun l _ => (((hq i).velocity l).sub ((hq k).velocity l)).pow 2

theorem link_cont (i k : I) : Continuous fun y => autonomous (q y) i k := by
  apply Continuous.mul continuous_const
  apply continuous_iff_continuousAt.mpr
  intro y
  let f := fun x => (((q x 0).p,(q x 0).ρ),PhaseDrag.dist2 (EulerRay.vel (q x)) 0 1)
  have hc : Continuous f := ((hq 0).pressure.prodMk (hq 0).rho).prodMk (dist_cont hq 0 1)
  exact ContinuousAt.comp (f:=f) (x:=y)
    (resistance_continuous (q y 0).pressure (q y 0).density (f y).2) hc.continuousAt

theorem heat_cont (i : I) :
    Continuous fun y => PhaseDrag.heat (EulerRay.vel (q y)) (autonomous (q y)) i :=
  (continuous_finset_sum _ fun k _ => (link_cont hq i k).mul (dist_cont hq i k)).div_const _

theorem force_cont (i : I) (l : V) :
    Continuous fun y => PhaseDrag.force (EulerRay.vel (q y)) (autonomous (q y)) i l :=
  continuous_finset_sum Finset.univ fun k _ => (link_cont hq i k).mul
    (((hq i).velocity l).sub ((hq k).velocity l))

omit hq
variable (P : FlowData) {t x z : X → ℝ} (hw : ContinuousLayer w)
    (ht : Continuous t) (hx : Continuous x) (hz : Continuous z)

include hw ht hx hz

theorem rhs_cont (i : I) (m : Kind) :
    Continuous fun y => rhs (g P.L P.hL) (value P.D P.B (z y) w (t y) (x y))
      (w.base.ux (t y) (x y)+thin (t y)) i m := by
  let q := fun y => value P.D P.B (z y) w (t y) (x y)
  have hq : ∀ i, Varies fun y => q y i := gas_cont P hw ht hx hz
  have hs := heat_cont hq i
  have hf := force_cont hq i
  have hδ := continuous_thin.comp ht
  cases m with
  | mass => exact continuous_const
  | momentum k => exact (hf k).neg
  | energy =>
    simp only [rhs,value,conduction,sub_zero]
    exact hs.sub (continuous_finset_sum _ fun k _ => ((hq i).velocity k).mul (hf k))
  | internal =>
    simp only [rhs,value,conduction,sub_zero]
    exact hs.sub (((hq i).pressure.sub continuous_const).mul
      ((hw.base.grad.comp (ht.prodMk hx)).add hδ))
  | entropy =>
    simp only [rhs,value,conduction,thermal,sub_zero]
    exact hs.div ((continuous_const.mul hδ).div ((hw.base.rho.comp ht).mul hδ)
      (fun _ => (density_pos w _).ne'))
      (fun _ => (div_pos (pressure_pos w _) (density_pos w _)).ne')

end Kasumi.Interaction
#print axioms Kasumi.Interaction.dist_cont
#print axioms Kasumi.Interaction.link_cont
#print axioms Kasumi.Interaction.heat_cont
#print axioms Kasumi.Interaction.force_cont
#print axioms Kasumi.Interaction.rhs_cont
