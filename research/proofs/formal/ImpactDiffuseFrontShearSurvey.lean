import ImpactDiffuseFrontShearRecovery

/-!
Adaptive wave design. The experimenter may launch a new pair of arbitrary C¹ shear signals for
each calorimetric query and use its signed result or an entire constitutive germ to select the
next experiment. Every realized transcript has finite length.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

inductive Survey (D : Regime) where
  | stop
  | inspect (p : Plane) (next : GermAt p → Survey D)
  | launch (P : Waves) (s : Gauge (experiment D P)) (next : ℝ → Survey D)

variable {D : Regime}

def answers : Survey D → Transcript
  | .stop, _ => []
  | .inspect p k, G => Sum.inr ⟨p,G⟩ :: answers (k G) G
  | .launch _ s k, G => Sum.inl (display s G) :: answers (k (display s G)) G

def launches : Survey D → List Waves
  | .stop => []
  | .inspect _ k => launches (k (energy D))
  | .launch P s k => P :: launches (k (display s (energy D)))

def inspections : Survey D → List Plane
  | .stop => []
  | .inspect p k => p :: inspections (k (energy D))
  | .launch _ s k => inspections (k (display s (energy D)))

def compile : Survey D → Protocol (DiffuseFront.experiment D)
  | .stop => .stop
  | .inspect p k => .inspect p (fun a => compile (k a))
  | .launch _ s k => .measure (reduceGauge s) (fun a => compile (k a))

def repeatWave (P : Waves) : Protocol (experiment D P) → Survey D
  | .stop => .stop
  | .inspect p k => .inspect p (fun v => repeatWave P (k v))
  | .measure s k => .launch P s (fun v => repeatWave P (k v))

theorem repeat_reduction (P : Waves) (T : Protocol (experiment D P)) :
    compile (repeatWave P T) = reduce T := by
  induction T with
  | stop => rfl
  | inspect p k ih =>
    rw [repeatWave,compile,reduce]
    exact congrArg (Protocol.inspect p) (funext ih)
  | measure s k ih =>
    rw [repeatWave,compile,reduce]
    exact congrArg (Protocol.measure _) (funext ih)

variable (T : Survey D)

theorem response (G : Plane → ℝ) : answers T G = logbook (compile T) G := by
  induction T with
  | stop => rfl
  | inspect p k ih => rw [compile,answers,logbook,ih]
  | launch P s k ih => rw [compile,answers,logbook,erase_display,ih]

theorem launch_count : (windows (compile T)).length = (launches T).length := by
  induction T with
  | stop => rfl
  | inspect p k ih => rw [compile,launches,windows,ih]; rfl
  | launch P s k ih =>
    rw [compile,launches,windows,erase_display,List.length_cons,List.length_cons,ih]
    rfl

theorem inspection_list : probes (compile T) = inspections T := by
  induction T with
  | stop => rfl
  | inspect p k ih => rw [compile,inspections,probes,ih]; rfl
  | launch P s k ih => rw [compile,inspections,probes,erase_display,ih]; rfl

theorem knows_iff (y : ℝ) :
    Knows D (answers T) y ↔ hiddenState D y ∈ inspections T := by
  rw [point_criterion y (response T),inspection_list]

theorem adaptive_neighborhood (y ε : ℝ) (he : 0 < ε)
    {V : Set Plane} (hv : IsOpen V) (hy : hiddenState D y ∈ V) :
    ∃ a b : ℝ, y < a ∧ a < b ∧ b < y+ε ∧ arc D a b ⊆ V ∧
      Ambiguous D (answers T) V a b := by
  obtain ⟨l,r,h₁,h₂,h₃,h₄,hp⟩ := every_neighborhood (compile T) hv y ε hy he
  exact ⟨l,r,h₁,h₂,h₃,h₄,from_base (response T) hp⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.repeat_reduction
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.response
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.launch_count
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.inspection_list
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.knows_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.adaptive_neighborhood
