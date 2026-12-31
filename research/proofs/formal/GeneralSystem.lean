import GeneralTrace
import GeneralNetwork

/-! The same fields enter the conservative and thermal laws. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

inductive Phase where
  | gas | liquid | solid
  deriving DecidableEq

structure Flow (C E I : Type*) [MeasurableSpace E] where
  geo : Geometry C E
  field : C → I → Bulk.Field
  phase : C → I → Phase
  transfer : C → X → I → I → Vec
  input : C → X → I → ℝ
  entropy : C → I → Scalar
  mode : E → I → Face.Mode

variable {C E I : Type*} [MeasurableSpace E] (p : Flow C E I)
def Flow.solid (c : C) (i : I) := decide (p.phase c i = Phase.solid)

def Flow.face (s : E) (i : I) : Face.Pair :=
  let z := p.geo.point s
  let side := fun c => traceAt (p.field c i) z (p.entropy c i z)
  ⟨side (p.geo.minus s), side (p.geo.plus s), p.geo.normal s, p.geo.speed s, p.mode s i⟩

def Flow.current (i : I) (J : Bulk.Field → Current) (c : C) := J (p.field c i)

variable [Fintype I]
def Flow.atPoint (c : C) (x : X) (i : I) : Bulk.Point :=
  ⟨p.field c i, x, actionAt (p.transfer c x) i, p.input c x i⟩

def Flow.sumCurrent (J : Bulk.Field → Current) (c : C) : Current :=
  fun k x => ∑ i, J (p.field c i) k x

def Flow.compression (c : C) (x : X) := ∑ i, (p.atPoint c x i).compression
def Flow.drag (c : C) (x : X) :=
  dragAt (p.transfer c x) (fun i => (p.atPoint c x i).velocity)
def Flow.visc (b : Bool) (c : C) (x : X) := loss (p.atPoint c x) (p.solid c) b
def Flow.press (s : E) := ∑ i, (p.face s i).compression
def Flow.shock (s : E) := ∑ i, (p.face s i).shock
def Flow.slip (s : E) := ∑ i, (p.face s i).slip

structure Interior (c : C) (x : X) : Prop where
  laws : ∀ i, (p.atPoint c x i).Laws
  viscosity : ∀ i, 0 ≤ (p.atPoint c x i).viscous
  reaction : Paired (p.transfer c x)
  dissipate : ∀ i l, 0 ≤ workAt (p.transfer c x) (fun j => (p.atPoint c x j).velocity) i l
  energy : ∑ i, p.input c x i = 0

structure RegularCurrents : Prop where
  mass : ∀ i, Smooth (p.current i Bulk.Field.mass)
  momentum : ∀ i j, Smooth (p.current i (fun b => b.momentum j))
  energy : ∀ i, Smooth (p.current i Bulk.Field.total)
  thermal : ∀ i, Smooth (p.current i Bulk.Field.thermal)
  piola : ∀ i a, Smooth (p.current i (fun b => b.column a))
  evolution : ∀ i j a, Smooth (p.current i (fun b => b.evolution j a))

theorem sum_smooth {J : Bulk.Field → Current} (h : ∀ i, Smooth (p.current i J)) :
    Smooth (p.sumCurrent J) :=
  fun c k => ContDiff.sum (fun i _ => h i c k)

theorem sum_rate {J : Bulk.Field → Current} (h : ∀ i, Smooth (p.current i J))
    (c : C) (x : X) :
    divergence (p.sumCurrent J c) x = ∑ i, divergence (J (p.field c i)) x := by
  unfold divergence
  rw [sum_comm (f := fun i k => dx k (J (p.field c i) k) x)]
  exact sum_congr rfl fun k _ => dx_sum (fun i => J (p.field c i) k)
    (fun i => (h i c k).differentiable le_rfl x) k

theorem sum_jump (J : Bulk.Field → Current) (s : E) :
    p.geo.jump (p.sumCurrent J) s = ∑ i, p.geo.jump (p.current i J) s := by
  simp only [Geometry.jump, normalFlux, Flow.current, Flow.sumCurrent, mul_sum, sum_sub_distrib]
  exact congrArg₂ (· - ·) sum_comm sum_comm

variable [Fintype C]
structure Solution : Prop where
  geometry : Variation p.geo
  cover : ∀ᵐ x ∂volume.restrict p.geo.zone, ∃! c, x ∈ p.geo.cell c
  regular : RegularCurrents p
  interior : ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c), Interior p c x
  transmission : ∀ᵐ s ∂p.geo.surface, ∀ i, (p.face s i).Laws

end Kasumi.General
#print axioms Kasumi.General.sum_smooth
#print axioms Kasumi.General.sum_rate
#print axioms Kasumi.General.sum_jump
