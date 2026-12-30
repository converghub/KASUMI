import ImpactDiffuseFrontBulk
import ImpactDiffuseFrontInterface

/-!
The full weak system on a three-dimensional moving plane, with its material readings and
measurable heat densities.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Rail (tilt)
variable (D : Regime) (j : Bool) (x : X)

open Flow
open Calorimetry (Site Experiment)

def mesh : Mesh Unit := .split (Curved.shock D.speed)
  (.leaf (region D false)) (.leaf (region D true))

def loading : Loads Unit := fun _ _ => rates D

def sites (e : Face Unit) (_ : Unit) : Site := ⟨D.m,hiddenState D (point e 2)⟩

def projection (y : Vec) : Plane := hiddenState D (y 1)

theorem projected : Continuous (projection D) := (hidden_continuous D).comp (continuous_apply 1)

theorem corner (l r : Mesh Unit) (i : Unit) :
    Calorimetry.corner (sites D) (Curved.shock D.speed) l r i = projection D := by
  funext y
  simp only [Calorimetry.corner,sites,point,meet,Curved.shock_face]
  rfl

theorem traceable : Calorimetry.traceable (sites D) (mesh D) := by
  refine ⟨trivial,trivial,fun i => ⟨nice (continuous_const (y:=D.m)),?_⟩⟩
  rw [corner]
  exact (projected D).measurable

theorem marked : Calorimetry.Labelled (occupied D) (stable D) (loading D) (sites D) (mesh D) univ :=
  ⟨trivial,trivial,Eventually.of_forall (fun y _ _ => measured D (face (Curved.shock D.speed) y))⟩

theorem strong : CoupledLaw (mesh D) (loading D) univ := by
  refine ⟨Eventually.of_forall (fun z _ => ?_),trivial,trivial,Eventually.of_forall
    (fun y _ => ⟨fun _ _ => rfl,fun _ => ?_⟩)⟩
  · simp only [mesh,select]
    split <;> exact interior _ _ _
  exact ⟨(Calorimetry.read_physical (measured D (face (Curved.shock D.speed) y))).1,
    compatible D (face (Curved.shock D.speed) y)⟩

theorem no_sources :
    compression (region D j) = 0 ∧ drag (region D j) = 0 ∧
    fluid (region D j) = 0 ∧ solid (region D j) = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext z <;>
    simp [compression,drag,fluid,solid,loss,region,PhaseDrag.heat,no_work,no_loss]

theorem heat : MeasurableHeat (mesh D) (loading D) := by
  obtain ⟨l₁,l₂,l₃,l₄⟩ := no_sources D false
  obtain ⟨r₁,r₂,r₃,r₄⟩ := no_sources D true
  have hz {φ : Scalar} (h : φ = 0) : Nice φ := h.symm ▸ nice continuous_const
  refine ⟨⟨hz l₁,hz r₁⟩,⟨hz l₂,hz r₂⟩,
    ⟨hz l₃,hz r₃⟩,⟨hz l₄,hz r₄⟩,
    ⟨trivial,trivial,?_⟩,⟨trivial,trivial,?_⟩,⟨trivial,trivial,?_⟩⟩ <;>
    apply nice <;> simp only [Function.comp_def,pressure,front,sliding,loading] <;>
    exact continuous_const

def experiment : Experiment Unit where
  p := mesh D
  J := (loading D)
  C := sites D
  A := univ
  S := (occupied D)
  F := (energy D)
  t := 0
  energy := tight D
  smooth i q := ⟨smooth D false i q,smooth D true i q⟩
  coupled := strong D
  regular := heat D
  physical := marked D
  trace := traceable D

theorem weak : Distribution (mesh D) (loading D) univ := by
  have h := (Calorimetry.governing (Calorimetry.base_law (experiment D))).2.1
  rw [Calorimetry.base_loads] at h
  exact h

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.projected
#print axioms Kasumi.Impact.Atlas.DiffuseFront.corner
#print axioms Kasumi.Impact.Atlas.DiffuseFront.traceable
#print axioms Kasumi.Impact.Atlas.DiffuseFront.marked
#print axioms Kasumi.Impact.Atlas.DiffuseFront.strong
#print axioms Kasumi.Impact.Atlas.DiffuseFront.no_sources
#print axioms Kasumi.Impact.Atlas.DiffuseFront.heat
#print axioms Kasumi.Impact.Atlas.DiffuseFront.weak
