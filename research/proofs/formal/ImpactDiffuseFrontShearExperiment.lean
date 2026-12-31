import ImpactDiffuseFrontShearBulk
import ImpactDiffuseFrontShearReading

/-!
A weak solution of the coupled system on all of three-dimensional space-time with a stratified
solid and a pair of elastic shear waves. Its admissible caloric laws are shared across all
incident Mach numbers of one medium.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

open Flow
open Calorimetry (Experiment law loads)

def mesh : Mesh Unit := .split (Curved.shock D.speed)
  (.leaf (region D P false)) (.leaf (region D P true))

theorem selected : (select (mesh D P) x).phase () = body D P (select (halves D) x) := by
  simp only [mesh,halves,select]
  split <;> rfl

theorem traceable : Calorimetry.traceable (sites D) (mesh D P) := by
  refine ⟨trivial,trivial,fun i => ⟨nice (continuous_const (y:=D.m)),?_⟩⟩
  rw [corner]
  exact (projected D).measurable

theorem marked : Calorimetry.Labelled (occupied D) (stable D) (loading D) (sites D) (mesh D P) univ :=
  ⟨trivial,trivial,Eventually.of_forall (fun y _ _ => measured D P _ (on_face D y))⟩

theorem strong : CoupledLaw (mesh D P) (loading D) univ := by
  refine ⟨Eventually.of_forall (fun z _ => ?_),trivial,trivial,Eventually.of_forall
    (fun y _ => ⟨fun _ _ => rfl,fun _ => ?_⟩)⟩
  · simp only [mesh,select]
    split <;> exact interior _ _ _ _
  exact ⟨(Calorimetry.read_physical (measured D P _ (on_face D y))).1,
    compatible D P _ (on_face D y)⟩

theorem no_sources :
    compression (region D P j) = 0 ∧ drag (region D P j) = 0 ∧
    fluid (region D P j) = 0 ∧ solid (region D P j) = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext z <;>
    simp [compression,drag,fluid,solid,loss,region,PhaseDrag.heat,no_work,no_loss]

theorem heat : MeasurableHeat (mesh D P) (loading D) := by
  obtain ⟨l₁,l₂,l₃,l₄⟩ := no_sources D P false
  obtain ⟨r₁,r₂,r₃,r₄⟩ := no_sources D P true
  have hz {φ : Scalar} (h : φ = 0) : Nice φ := h.symm ▸ nice continuous_const
  refine ⟨⟨hz l₁,hz r₁⟩,⟨hz l₂,hz r₂⟩,
    ⟨hz l₃,hz r₃⟩,⟨hz l₄,hz r₄⟩,
    ⟨trivial,trivial,?_⟩,⟨trivial,trivial,?_⟩,⟨trivial,trivial,?_⟩⟩ <;>
    apply nice <;> simp only [Function.comp_def,pressure,front,sliding,loading] <;>
    exact continuous_const

def experiment : Experiment Unit where
  p := mesh D P
  J := loading D
  C := sites D
  A := univ
  S := occupied D
  F := energy D
  t := 0
  energy := tight D
  smooth i q := ⟨flux_regular D P false i q,flux_regular D P true i q⟩
  coupled := strong D P
  regular := heat D P
  physical := marked D P
  trace := traceable D P

theorem weak : Distribution (mesh D P) (loading D) univ := by
  have h := (Calorimetry.governing (Calorimetry.base_law (experiment D P))).2.1
  rw [Calorimetry.base_loads] at h
  exact h

theorem every_law {G : Plane → ℝ} (hg : law (DiffuseFront.experiment D) G) :
    CoupledLaw (mesh D P) (loads (experiment D P) G) univ ∧
    Distribution (mesh D P) (loads (experiment D P) G) univ ∧
    (∀ i q, rhs (loads (experiment D P) G) i q = rhs (loading D) i q) := by
  obtain ⟨hc,hd,hr,_⟩ := Calorimetry.governing (E:=experiment D P) hg
  exact ⟨hc,hd,hr⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.selected
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.traceable
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.marked
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.strong
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.no_sources
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.heat
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.weak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.every_law
