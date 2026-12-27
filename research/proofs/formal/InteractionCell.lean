import InteractionPartition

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
variable (P : FlowData) (h : Admits a p) (c r : ℝ)

structure Sample where
  field : Fan.Field
  localX : ℝ

def evaluate (f : Kernel) (t X : ℝ) (s : Sample) := f t X s.field s.localX

def sideAt (t X : ℝ) : Sample :=
  ⟨active P h r t (r*(X-(c+P.D*t))),X-(c+P.D*t)⟩

def cellAt (t X : ℝ) : Sample :=
  if X ≤ c+P.D*t then sideAt P h c (-1) t X else sideAt P h c 1 t X

theorem cell_global (t X : ℝ) : ContinuousLayer (cellAt P h c t X).field := by
  unfold cellAt
  split <;> exact global_active ..

variable {f : Kernel} (hf : SmoothKernel f) (ht : t ∈ times a)
include hf ht

theorem left_integral :
    IntegralAt (fun X => evaluate f t X (sideAt P h c (-1) t X))
    (c+P.D*t-2) (c+P.D*t)
    (foldHalf P h c (-1) (block P.D f t)) := by
  apply integral_congr_on (by linarith)
    (reflected (radial_integral P h c (-1) hf ht) (c+P.D*t))
  intro X _
  simp only [readAt,lab,evaluate,sideAt,neg_one_mul,neg_sub,add_sub_cancel]

theorem right_integral :
    IntegralAt (fun X => evaluate f t X (sideAt P h c 1 t X))
    (c+P.D*t) (c+P.D*t+2)
    (foldHalf P h c 1 (block P.D f t)) := by
  apply integral_congr_on (by linarith)
    (shifted (radial_integral P h c 1 hf ht) (c+P.D*t))
  intro X _
  simp only [readAt,lab,evaluate,sideAt,one_mul,add_sub_cancel]

theorem cell_integral :
    IntegralAt (fun X => evaluate f t X (cellAt P h c t X))
    (c+P.D*t-2) (c+P.D*t+2)
    (foldPair P h c (block P.D f t)) := by
  rw [foldPair,add_comm (foldHalf _ _ _ _ _)]
  exact bridge (evaluate f t) (by linarith) (by linarith)
    (left_integral P h c hf ht) (right_integral P h c hf ht)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.cell_global
#print axioms Kasumi.Interaction.left_integral
#print axioms Kasumi.Interaction.right_integral
#print axioms Kasumi.Interaction.cell_integral
