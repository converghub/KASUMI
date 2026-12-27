import BuriedWeakStudy

/-! For any continuous scalar reading of the simultaneous phase states, the single integral on the moving Eulerian interval exists and gives the previously defined cell record. -/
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

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (z : ℝ) (ψ : Buried.Gauge)

def actual (t : ℝ) (ψ : Buried.Gauge) :=
  ∫ X in ξ+P.D*t..finish T ξ+P.D*t, ψ (stateAt P T ξ t X z)

def readKernel : Kernel := fun t _ w x => ψ (value P.D P.b z w t x)

def RegularGauge (ψ : Buried.Gauge) :=
  ∀ q : (ℝ × ℝ) × ℝ → I → State V, (∀ i, Varies (fun y => q y i)) →
    Continuous fun y => ψ (q y)

theorem read_regular (hc : Continuous P.b) (hψ : RegularGauge ψ) :
    SmoothKernel (readKernel P z ψ) := by
  intro w hw
  exact hψ _ (fun i => varies hc hw (continuous_fst.fst) continuous_snd continuous_const i)

theorem gauge_tile (h : Admits a p) (c t : ℝ) :
    foldPair P h c (block P.D (readKernel P z ψ) t) = cell h P.D P.b z P.α t ψ := by
  simp only [foldPair,foldHalf,block,readKernel,shock,contact,movingEdge,fixed,cell,
    innerHalf,edgeHalf,sectionOf]
  ring

theorem read_one (hc : Continuous P.b) (hψ : RegularGauge ψ) (ht : t ∈ times a) :
    IntegralAt (fun X => ψ (stateAt P T ξ t X z)) (ξ+P.D*t) (finish T ξ+P.D*t)
      (read P.D P.b z P.α T t ψ) := by
  classical
  let F := fun p => if h : Admits a p then cell h P.D P.b z P.α t ψ else 0
  rw [Buried.read,transform T (fun _ h => cell h P.D P.b z P.α t ψ) F
    (by intro p hp; simp only [F,dif_pos hp]),←flat_sum]
  have he := spatial_identity P T ξ (read_regular P z ψ hc hψ) ht
  have hh : foldTrain P T ξ (block P.D (readKernel P z ψ) t) =
      ∑ k : Index T, F (T.points.get k) := by
    unfold foldTrain
    apply Finset.sum_congr rfl
    intro k _
    rw [gauge_tile]
    simp only [F,dif_pos (ok T k)]
  rw [hh] at he
  exact he

theorem actual_eq (hc : Continuous P.b) (hψ : RegularGauge ψ) (ht : t ∈ times a) :
    actual P T ξ z t ψ = read P.D P.b z P.α T t ψ :=
  (read_one P T ξ z ψ hc hψ ht).result

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.read_regular
#print axioms Kasumi.BuriedWeak.gauge_tile
#print axioms Kasumi.BuriedWeak.read_one
#print axioms Kasumi.BuriedWeak.actual_eq
