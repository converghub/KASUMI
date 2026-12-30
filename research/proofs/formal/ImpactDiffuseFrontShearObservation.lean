import ImpactDiffuseFrontShearPopulation

/-!
Adaptive observations for a fixed shearing experiment. Removing the wave leaves the entire
list of answers unchanged, including the chosen sequence of point inspections and windows.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable {D : Regime} {P : Waves}

open Calorimetry

def reduceGauge (s : Gauge (experiment D P)) : Gauge (DiffuseFront.experiment D) :=
  fun i => erase D P (s i)

def reduce : Protocol (experiment D P) → Protocol (DiffuseFront.experiment D)
  | .stop => .stop
  | .inspect p k => .inspect p (fun a => reduce (k a))
  | .measure s k => .measure (reduceGauge s) (fun a => reduce (k a))

def directGauge (P : Waves) (s : Gauge (DiffuseFront.experiment D)) : Gauge (experiment D P) :=
  fun i => attach D P (s i)

def direct (P : Waves) : Protocol (DiffuseFront.experiment D) → Protocol (experiment D P)
  | .stop => .stop
  | .inspect p k => .inspect p (fun a => direct P (k a))
  | .measure s k => .measure (directGauge P s) (fun a => direct P (k a))

theorem reduce_direct (P : Waves) (Q : Protocol (DiffuseFront.experiment D)) :
    reduce (direct P Q) = Q := by
  induction Q with
  | stop => rfl
  | inspect p k ih => rw [direct,reduce]; exact congrArg (Protocol.inspect p) (funext ih)
  | measure s k ih => rw [direct,reduce]; exact congrArg (Protocol.measure s) (funext ih)

theorem direct_reduce (Q : Protocol (experiment D P)) : direct P (reduce Q) = Q := by
  induction Q with
  | stop => rfl
  | inspect p k ih => rw [reduce,direct]; exact congrArg (Protocol.inspect p) (funext ih)
  | measure s k ih => rw [reduce,direct]; exact congrArg (Protocol.measure s) (funext ih)

theorem erase_display (s : Gauge (experiment D P)) (G : Plane → ℝ) :
    display s G = display (reduceGauge s) G := by
  rw [display,heat_same,heat_same]
  rfl

variable (Q : Protocol (experiment D P))

theorem transcript (G : Plane → ℝ) : logbook Q G = logbook (reduce Q) G := by
  induction Q with
  | stop => rfl
  | inspect p k ih => rw [reduce,logbook,logbook,ih]
  | measure s k ih => rw [reduce,logbook,logbook,erase_display,ih]

theorem reduced_windows : windows (reduce Q) = (windows Q).map reduceGauge := by
  induction Q with
  | stop => rfl
  | inspect p k ih => rw [reduce,windows,windows,ih]; rfl
  | measure s k ih => rw [reduce,windows,windows,erase_display,ih,List.map_cons]; rfl

theorem reduced_length : (windows (reduce Q)).length = (windows Q).length := by
  rw [reduced_windows,List.length_map]

theorem reduced_points : probes (reduce Q) = probes Q := by
  induction Q with
  | stop => rfl
  | inspect p k ih => rw [reduce,probes,probes,ih]; rfl
  | measure s k ih => rw [reduce,probes,probes,erase_display,ih]; rfl

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reduce_direct
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.direct_reduce
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.erase_display
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.transcript
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reduced_windows
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reduced_length
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reduced_points
