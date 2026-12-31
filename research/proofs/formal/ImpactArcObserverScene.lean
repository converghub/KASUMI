import ImpactArcObserverLabel

/-! A concrete calibrated experiment over the whole viscosity window. The mesh need not be independent of the solid material. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

theorem trace (r : Rig) (p : Flow.Mesh Bool) : traceable (mark r) p := by
  induction p with
  | leaf => trivial
  | split g l z il iz =>
    refine ⟨il,iz,fun i => ?_⟩
    have hm : MeasurableSet {y | solidWave (meet g l z y)} := by
      by_cases hn : g.n = 1
      · simp only [solidWave,meet,point,hn,eq_self,true_and]
        exact (isOpen_lt continuous_const ((continuous_apply _).comp (face_cont _))).measurableSet
      simp [solidWave,meet,hn]
    unfold Calorimetry.corner
    simp only [mark,apply_ite Site.mass,apply_ite Site.state]
    exact ⟨Nice.choose hm (nice continuous_const) (nice continuous_const),
      Measurable.ite hm measurable_const measurable_const⟩

def scene (h : MaterialConditions r w S) (v : Models r) : Experiment Bool where
  p := experiment r f c S
  J := curved r f c (Rail.Stability.heat v)
  C := mark r
  A := Rim.domain r c
  S := stations r
  F := v.F
  t := 0
  energy := tight v
  smooth := Rail.Window.smooth f c h
  coupled := Rail.Window.coupled f c h v (Subset.refl _)
  regular := Rail.Window.measurable f c h _
  physical := physical f c h v
  trace := trace r _

theorem unchanged (G : Plane → ℝ) :
    (∀ i k, Flow.rhs (Calorimetry.loads (scene f c h v) G) i k =
      Flow.rhs (Rim.loads r f c) i k) ∧
    Flow.Distribution (experiment r f c S) (Calorimetry.loads (scene f c h v) G)
      (Rim.domain r c) := by
  refine ⟨fun i k => (invariance _ _ _ i k).trans (curved_rhs f c r _ i k),?_⟩
  exact (Calorimetry.weak_iff _ _ _).mpr (Rail.Window.distribution f c h v (Subset.refl _))

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.trace
#print axioms Kasumi.Impact.Atlas.ArcObserver.unchanged
