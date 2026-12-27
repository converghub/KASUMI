import InteractionEulerian
import InteractionTraces
import BuriedWeakGauge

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


open MeasureTheory
variable (P : FlowData) (T : Buried.Train a) (ξ z : ℝ) (ψ : Buried.Gauge)

def signal (t : ℝ) (ψ : Buried.Gauge) :=
  ∫ X in ξ+P.D*t..finish T ξ+P.D*t, Fan.span t * ψ (stateAt P T ξ t X z)

def readKernel : Kernel := fun t _ w x => Fan.span t * ψ (value P.D P.B z w t x)

theorem read_regular (hψ : RegularGauge ψ) :
    SmoothKernel (readKernel P z ψ) := by
  intro w hw
  exact (continuous_const.add continuous_fst.fst).mul
    (hψ _ (fun i => gas_cont P hw continuous_fst.fst continuous_snd continuous_const i))

theorem gauge_rear (h : Admits a p) (c r : ℝ) (hr : r^2=1) (ht : t ∈ times a) :
    block P.D (readKernel P z ψ) t c r (BuriedWeak.fixed 0) (BuriedWeak.shock a p) (rear h P.α r)
    = sectionOf P.D P.B z r t ψ (middle h P.α r) 0 (core a p t) := by
  apply intervalIntegral.integral_congr
  simp only [BuriedWeak.fixed,BuriedWeak.shock]
  rw [uIcc_of_le (Buried.partition h ht).1.le]
  intro u hu
  have hx : 0 ≤ r*(r*u) := by rw [←mul_assoc,←sq,hr,one_mul]; exact hu.1
  simp only [readKernel,rear_same h P.D P.B z P.α r hx ht]

theorem gauge_half (h : Admits a p) (c r : ℝ) (hr : r^2=1) (ht : t ∈ times a) :
    foldHalf P h c r (block P.D (readKernel P z ψ) t) =
    interiorHalf h P.D P.B z P.α r t ψ + edgeHalf P.D P.B z r t ψ := by
  rw [foldHalf,gauge_rear P z ψ h c r hr ht]
  simp only [interiorHalf,edgeHalf,block,sectionOf,readKernel,fore_same h P.D P.B z P.α r ht,
    mid_same P.D P.B z P.α r ht,contact,movingEdge,BuriedWeak.fixed,BuriedWeak.shock]

theorem gauge_tile (h : Admits a p) (c : ℝ) (ht : t ∈ times a) :
    foldPair P h c (block P.D (readKernel P z ψ) t) = cell h P.D P.B z P.α t ψ := by
  rw [foldPair,gauge_half P z ψ h c 1 (by norm_num) ht,
    gauge_half P z ψ h c (-1) (by norm_num) ht,cell,add_add_add_comm]

theorem read_one (hψ : RegularGauge ψ) (ht : t ∈ times a) :
    IntegralAt (fun X => Fan.span t * ψ (stateAt P T ξ t X z)) (ξ+P.D*t) (finish T ξ+P.D*t)
      (read P.D P.B z P.α T t ψ) := by
  classical
  let F := fun p => if h : Admits a p then cell h P.D P.B z P.α t ψ else 0
  rw [Fan.read,Buried.transform T (fun _ h => cell h P.D P.B z P.α t ψ) F
    (by intro p hp; simp only [F,dif_pos hp]),←flat_sum]
  have he := spatial_identity P T ξ (read_regular P z ψ hψ) ht
  have hh : foldTrain P T ξ (block P.D (readKernel P z ψ) t) =
      ∑ k : Index T, F (T.points.get k) := by
    unfold foldTrain
    apply Finset.sum_congr rfl
    intro k _
    rw [gauge_tile P z ψ _ _ ht]
    simp only [F,dif_pos (ok T k)]
  rw [hh] at he
  exact he

theorem sample_equals (hψ : RegularGauge ψ) (ht : t ∈ times a) :
    signal P T ξ z t ψ = read P.D P.B z P.α T t ψ :=
  (read_one P T ξ z ψ hψ ht).result

end Kasumi.Interaction
#print axioms Kasumi.Interaction.read_regular
#print axioms Kasumi.Interaction.gauge_rear
#print axioms Kasumi.Interaction.gauge_half
#print axioms Kasumi.Interaction.gauge_tile
#print axioms Kasumi.Interaction.read_one
#print axioms Kasumi.Interaction.sample_equals
