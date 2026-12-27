import InteractionRates
import InteractionReady
import BuriedWeakStreamCont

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


structure FlowData where
  D : ℝ
  B : ℝ
  α : ℝ
  L : I → ℝ
  hL : ∀ i, 0 ≤ L i

structure ContinuousLayer (w : Fan.Field) : Prop where
  base : Global w.base
  slip : Continuous (Function.uncurry w.a)

theorem of_layer (hw : RegularLayer a w) : ContinuousLayer w :=
  ⟨hw.globalBase,hw.slip⟩

theorem rear_cont (h : Admits a p) (α r : ℝ) : ContinuousLayer (rear h α r) :=
  ⟨global_middle h α,continuous_const.mul ((wake_cont a p).comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))).sqrt⟩

theorem fore_cont (h : Admits a p) (α r : ℝ) : ContinuousLayer (fore h α r) :=
  ⟨global_inlet h α r,global_frozen ..⟩

theorem mid_cont (a : Range) (p α r : ℝ) : ContinuousLayer (mid a p α r) :=
  ⟨global_buffer a α r,global_frozen ..⟩

theorem far_cont (r : ℝ) : ContinuousLayer (outerLayer r) :=
  ⟨global_ambient r,continuous_const.mul (continuous_const.sub
      (continuous_const.mul continuous_fst)).sqrt⟩

variable {X : Type*} [TopologicalSpace X]
variable (P : FlowData) {t x z : X → ℝ} (hw : ContinuousLayer w)
    (ht : Continuous t) (hx : Continuous x) (hz : Continuous z)

include hw ht hx hz
theorem gas_cont (i : I) :
    Varies (fun y => value P.D P.B (z y) w (t y) (x y) i) := by
  have hc := continuous_thin.comp ht
  refine ⟨continuous_const.mul ((hw.base.rho.comp ht).mul hc),
    continuous_const.mul (continuous_const.mul hc),?_⟩
  intro k
  fin_cases k
  · exact continuous_const.add (hw.base.norm.comp (ht.prodMk hx))
  · exact continuous_const.add (continuous_const.mul (hw.slip.comp (ht.prodMk hx)))
  exact (hz.add (hw.base.shear.comp (ht.prodMk hx))).mul hc

theorem flux_cont (n : Axis V) (i : I) (m : Kind) :
    Continuous fun y => stream n (g P.L P.hL i) (value P.D P.B (z y) w (t y) (x y) i) m :=
  stream_cont (gas_cont P hw ht hx hz i) n _ m

end Kasumi.Interaction
#print axioms Kasumi.Interaction.of_layer
#print axioms Kasumi.Interaction.rear_cont
#print axioms Kasumi.Interaction.fore_cont
#print axioms Kasumi.Interaction.mid_cont
#print axioms Kasumi.Interaction.far_cont
#print axioms Kasumi.Interaction.gas_cont
#print axioms Kasumi.Interaction.flux_cont
