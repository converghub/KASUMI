import BuriedWeakPartition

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
variable (P : Setup) (h : Admits a p) (c r : ℝ)

structure Sample where
  field : Buried.Field
  localX : ℝ

def evaluate (f : Kernel) (t X : ℝ) (s : Sample) := f t X s.field s.localX

def sideAt (t X : ℝ) : Sample :=
  ⟨active P h r t (r*(X-(c+P.D*t))),X-(c+P.D*t)⟩

def cellAt (t X : ℝ) : Sample :=
  if X ≤ c+P.D*t then sideAt P h c (-1) t X else sideAt P h c 1 t X

theorem cell_global (t X : ℝ) : Global (cellAt P h c t X).field := by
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

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.cell_global
#print axioms Kasumi.BuriedWeak.left_integral
#print axioms Kasumi.BuriedWeak.right_integral
#print axioms Kasumi.BuriedWeak.cell_integral
