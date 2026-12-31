import ImpactArcObserverResponse
import ImpactAppMaterialExposure

/-! Two instruments realized in space and time. A smooth nonnegative window detects the arc and the slip line at once. The tracking box gives a second, exactly calibrated observation. -/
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

open Control
open Rail.AppMaterial (tracking)
variable {T L : ℝ}

theorem gauge_gain (u : Sensor (scene f c h v)) :
    gain f c h v (positiveGauge u) = flux r * exposure r u.φ := by
  change flux r * exposure r u.φ - flux r * exposure r 0 = _
  simp [exposure,area]

theorem sensor (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    ∃ u : Sensor (scene f c h v), Test u.φ ∧ tsupport u.φ ⊆ Rim.span r c T ∧
      u.φ (Rim.crossing r c (T/2) 0) = 1 ∧ u.φ (Rail.junction r (T/2) 0) = 1 ∧
      0 < Surface.pairing (Rim.sheet c) (Surface.momentumFlow (Rim.energy c) 1) u.φ ∧
      0 < gain f c h v (positiveGauge u) ∧
      (∀ m : Models r, ∀ i,
        0 < Flow.heats (experiment r f c S) (Calorimetry.loads (scene f c h v) m.F) u.φ i) := by
  obtain ⟨φ,hp,hn,hk,hc,hj,hp',_⟩ := Rim.detects r f c hT ht
  have hs := (subset_tsupport φ).trans (hk.trans (Rim.sample (c := c) hT ht).inside)
  let u : Sensor (scene f c h v) := smoothSensor φ hp hs hn
  have hj' : 0 < φ (Rail.junction r (T/2) 0) := hj.symm ▸ one_pos
  have he : Rail.Sees r u.φ :=
    ⟨nice hp.smooth.continuous,hp.cpt,hs.trans inter_subset_left,hn,T/2,0,
      hp.smooth.continuous.continuousAt.eventually (eventually_gt_nhds hj')⟩
  refine ⟨u,hp,hk,hc,hj,hp',?_,fun m i => ?_⟩
  · rw [gauge_gain]
    exact mul_pos (positive_flux r) (strictly_seen he)
  rw [exact_loads]
  exact (Rail.Window.active f c h m u.φ he).1 i

def region {a b : ℝ} {ws : List Wall} (u : Rim.Sample r c ws a b) :
    Region (scene f c h v) := ⟨ws,a,b,u.time,u.compact,u.inside⟩

def follow (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hL : 0 < L) :=
  region f c h v (Rail.AppMaterial.moving hL hT ht)

theorem capture_gain (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hL : 0 < L) :
    gain f c h v (Calorimetry.capture (follow f c h v hT ht hL)) =
      flux r * (2*T*c.R) := by
  rw [Calorimetry.capture,gauge_gain]
  exact congrArg (flux r * ·) (Rail.AppMaterial.solid_exposure r c hT hL)

theorem box_mass (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hL : 0 < L) :
    recorded (scene f c h v) (Control.unit (slab 0 T (tracking r c L))) =
      ENNReal.ofReal (flux r * (2*T*c.R)) • Measure.dirac (hidden r) := by
  rw [←capture_gain f c h v hT ht hL,Calorimetry.capture,gauge_gain]
  exact dirac f c h v (slabSensor (follow f c h v hT ht hL))

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.gauge_gain
#print axioms Kasumi.Impact.Atlas.ArcObserver.sensor
#print axioms Kasumi.Impact.Atlas.ArcObserver.capture_gain
#print axioms Kasumi.Impact.Atlas.ArcObserver.box_mass
