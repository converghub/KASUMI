import ImpactArcObserverJump

/-! Identify the thermal marks on the actual graph partition. Liquid, gas and sliding joints are fixed. Only the solid crossings share the unknown law. -/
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

def labels (v : Models r) (J : Flow.Loads Bool) (e : Flow.Face Bool) :=
  ∀ i, Reading (stations r) v.stable e.g (point e) (e.l.phase i) (e.r.phase i) (J e i)
    (mark r e i)

theorem off {J : Flow.Loads Bool} {e : Flow.Face Bool}
    (he : ¬solidWave e) (hj : Flow.Contacts J e) : labels v J e := by
  intro i
  rw [mark,if_neg he]
  exact Reading.fixed (hj.2 i).1

theorem stack {A : Set X} {j : Bool} {J : Flow.Loads Bool}
    (hc : OnEdges (Flow.Contacts J) (Reinforced.mesh S (Rim.stack r f c j)) A) :
    OnEdges (labels v J) (Reinforced.mesh S (Rim.stack r f c j)) A := by
  refine ⟨⟨trivial,trivial,?_⟩,⟨trivial,trivial,?_⟩,?_⟩
  · exact hc.1.2.2.mono fun _ he hz =>
      off v (fun hl => (by decide : (2 : Slot) ≠ 1) hl.1) (he hz)
  · exact hc.2.1.2.2.mono fun _ he hz =>
      off v (fun hl => (by decide : (2 : Slot) ≠ 1) hl.1) (he hz)
  exact hc.2.2.mono fun _ he hz =>
    off v (fun hl => (by decide : (2 : Slot) ≠ 1) hl.1) (he hz)

include h

theorem longitudinal (y : Vec) (hy : face (shock r.D) y 2 < 2) :
    labels v (curved r f c (Rail.Stability.heat v)) (boundary r f c S y) := by
  by_cases hu : solidWave (boundary r f c S y)
  · intro i
    rw [curved,replace,if_pos hu,mark,if_pos hu]
    have he : 1 < face (shock r.D) y 2 := hu.2
    have hn : ¬ level (Rim.graph c) (face (shock r.D) y) ≤ 0 := fun hl =>
      (zero_lt_one.trans he).asymm (Rim.below c _ hl)
    simp only [boundary,meet,Reinforced.near_mesh,Rim.adjacent,if_neg hn,Rail.adjacent,
      if_neg (not_le.mpr he),if_neg (not_le.mpr (zero_lt_one.trans he))]
    exact reading i _ hy v h
  exact off v hu (Rail.Window.contacts f c y h v hy)

theorem physical :
    Labelled (stations r) v.stable (curved r f c (Rail.Stability.heat v)) (mark r)
      (experiment r f c S) (Rim.domain r c) := by
  have hc := (Rail.Window.coupled f c h v (Subset.refl _)).2
  exact ⟨stack f c v hc.1,stack f c v hc.2.1,Eventually.of_forall fun y hy =>
    longitudinal f c h v y hy.1.2.2⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.off
#print axioms Kasumi.Impact.Atlas.ArcObserver.stack
#print axioms Kasumi.Impact.Atlas.ArcObserver.longitudinal
#print axioms Kasumi.Impact.Atlas.ArcObserver.physical
