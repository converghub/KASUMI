import InteractionWeighted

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

variable (P : FlowData) (T : Buried.Train a) (ξ z : ℝ)

def observedGain (t : ℝ) := ∑ i, (stock P T ξ i .internal dilation panel t -
  stock P T ξ i .internal dilation panel 0)
def observedWork (t : ℝ) := ∑ i, (bulkWork P T ξ i dilation panel 0 t +
  singular P dilation panel T ξ 0 t (reversible P.L i))
def observedShock (t : ℝ) := ∑ i, singular P dilation panel T ξ 0 t (irreversible i)
def observedDrag (t : ℝ) := ∑ i, bulkDrag P T ξ i dilation panel 0 t

variable (ht : t ∈ times a)
include ht

theorem observed_law : observedGain P T ξ t =
    observedWork P T ξ t + observedShock P T ξ t + observedDrag P T ξ t := by
  have hj : Icc 0 t ⊆ times a := fun _ h => ⟨h.1,h.2.trans ht.2⟩
  unfold observedGain observedWork observedShock observedDrag
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => panel_budget P T ξ i ht.1 hj

theorem gain_identity :
    observedGain P T ξ t = Fan.gain P.D P.B z P.α P.L P.hL T t := by
  have h₀ : (0:ℝ) ∈ times a := ⟨le_rfl,(window_pos a).le⟩
  simp only [observedGain,fun i => panel_stock P T ξ i t z ht,
    fun i => panel_stock P T ξ i 0 z h₀,Fan.gain,readEnergy,Fan.read,unpack,
    Fan.internal,energyStore,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun (i : I) (k : Index T) => cell (ok T k) P.D P.B z P.α 0
      (fun q => FrontHeat.U (g P.L P.hL i) (q i)))]

theorem work_identity :
    observedWork P T ξ t = readWork P.D P.B z P.α P.L P.hL T t := by
  have hb := observed_law P T ξ ht
  rw [gain_identity P T ξ z ht,train_budget _ _ _ _ _ _ _ t ht,observedShock,observedDrag,
    shock_identity P T ξ z ht.1,drag_identity P T ξ z ht] at hb
  exact (add_right_cancel (add_right_cancel hb)).symm

end Kasumi.Interaction
#print axioms Kasumi.Interaction.observed_law
#print axioms Kasumi.Interaction.gain_identity
#print axioms Kasumi.Interaction.work_identity
