import InteractionSelect
import BuriedWeakEulerian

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
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)

def sample (t X : ℝ) : Sample :=
  assemble ξ P.D t T.points.length (fun k => cellAt P (ok T k) (site ξ k.val) t) X

def stateAt (t X z : ℝ) : I → State V :=
  value P.D P.B z (sample P T ξ t X).field t (sample P T ξ t X).localX

def gradientAt (t X : ℝ) :=
  (sample P T ξ t X).field.base.ux t (sample P T ξ t X).localX + thin t

def kernelAt (f : Kernel) (t X : ℝ) := evaluate f t X (sample P T ξ t X)

def spatial (f : Kernel) (t : ℝ) :=
  ∫ X in ξ+P.D*t..finish T ξ+P.D*t, kernelAt P T ξ f t X

def spacetime (f : Kernel) (t₀ t₁ : ℝ) := ∫ t in t₀..t₁, spatial P T ξ f t

theorem sample_global (t X : ℝ) : ContinuousLayer (sample P T ξ t X).field :=
  assemble_global ξ P.D t _ X fun k => cell_global P (ok T k) _ _ _

theorem spatial_identity {f : Kernel} (hf : SmoothKernel f) (ht : t ∈ times a) :
    IntegralAt (kernelAt P T ξ f t) (ξ+P.D*t) (finish T ξ+P.D*t)
      (foldTrain P T ξ (block P.D f t)) := by
  apply assemble_integral ξ P.D t f
    (fun k : Index T => cellAt P (ok T k) (site ξ k.val) t)
    (fun k : Index T => foldPair P (ok T k) (site ξ k.val) (block P.D f t))
  intro k
  rw [←edge_left,←edge_right]
  exact cell_integral P (ok T k) _ hf ht

theorem spatial_eq {f : Kernel} (hf : SmoothKernel f) (ht : t ∈ times a) :
    spatial P T ξ f t = foldTrain P T ξ (block P.D f t) :=
  (spatial_identity P T ξ hf ht).result

theorem select_at (D t X : ℝ) {n : ℕ} (F : Fin n → ℝ → Sample) (k : Fin n)
    (hX : X ∈ Ioc (boundary ξ D t k.val) (boundary ξ D t (k.val+1))) :
    assemble ξ D t n F X = F k X := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.lastCases with
    | last =>
      have hh : ¬X ≤ boundary ξ D t n := not_le.mpr hX.1
      rw [assemble,if_neg hh]
    | cast k =>
      have hh : X ≤ boundary ξ D t n := hX.2.trans
        (boundary_order ξ n (k.val+1) (Nat.succ_le_of_lt k.isLt) D t)
      rw [assemble,if_pos hh]
      exact ih _ k hX

theorem sampleAt (k : Index T) (t X : ℝ)
    (hX : X ∈ Ioc (site ξ k.val+P.D*t-2) (site ξ k.val+P.D*t+2)) :
    sample P T ξ t X = cellAt P (ok T k) (site ξ k.val) t X := by
  rw [edge_left,edge_right] at hX
  exact select_at ξ P.D t X (fun k : Index T => cellAt P (ok T k) (site ξ k.val) t) k hX

end Kasumi.Interaction
#print axioms Kasumi.Interaction.sample_global
#print axioms Kasumi.Interaction.spatial_identity
#print axioms Kasumi.Interaction.spatial_eq
#print axioms Kasumi.Interaction.select_at
#print axioms Kasumi.Interaction.sampleAt
