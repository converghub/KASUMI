import ImpactArcObserverNoise

/-! Exact scalar posterior from one realized transcript. The strip intercept and aperture depend on the fixed geometry and the gauge only. Arbitrary independent bounded errors from different readings are permitted. -/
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

open Envelope.Observation (moment residual_eval)
variable (P : Protocol (scene f c h v)) (s : Gauge (scene f c h v))

variable (e : Stream) {ε q : ℝ} {A B : Set Plane}
variable {Z Y : Set (Report (scene f c h v))}

def scanned := sites (locations P v.F e)
def received : Set (Report (scene f c h v)) := {z | z ∈ reports P v.F e}
def feasibleRates (ε : ℝ) :=
  {q | ∃ m : Models r, ∃ d, bounded ε d ∧ noisy P m.F d = noisy P v.F e ∧
    Rail.Stability.heat m = q}

def strip (ε : ℝ) (z : Report (scene f c h v)) :=
  {q | |intercept f c h v z.1 + aperture f c h v z.1 * q - z.2| ≤ ε}

def compatibleRates (ε : ℝ) (A : Set Plane) (Z : Set (Report (scene f c h v))) :=
  {q ∈ rates v A | ∀ z ∈ Z, q ∈ strip f c h v ε z}

theorem read_iff (hε : 0 ≤ ε) :
    feasibleRates f c h v P e ε =
      compatibleRates f c h v ε (scanned f c h v P e) (received f c h v P e) := by
  ext q
  constructor
  · rintro ⟨m,d,hd,hn,rfl⟩
    obtain ⟨hr,hp⟩ := (replay P v.F m.F e hε).mp ⟨d,hd,hn⟩
    refine ⟨⟨m,hp,rfl⟩,fun z hz => ?_⟩
    have ha := hr z hz
    rw [scalar] at ha
    exact ha
  rintro ⟨⟨m,hp,rfl⟩,hr⟩
  have hs : ∀ z ∈ reports P v.F e, |display z.1 m.F - z.2| ≤ ε := by
    intro z hz
    rw [scalar]
    exact hr z hz
  obtain ⟨d,hd,hn⟩ := (replay P v.F m.F e hε).mpr ⟨hs,hp⟩
  exact ⟨m,d,hd,hn,rfl⟩

theorem nominal (he : bounded ε e) :
    Rail.Stability.heat v ∈ feasibleRates f c h v P e ε := ⟨v,e,he,rfl,rfl⟩

theorem scanned_finite : (scanned f c h v P e).Finite := by
  classical
  exact (locations P v.F e).toFinset.finite_toSet.subset fun _ hx => List.mem_toFinset.mpr hx

theorem received_finite : (received f c h v P e).Finite := by
  classical
  exact (reports P v.F e).toFinset.finite_toSet.subset fun _ hx => List.mem_toFinset.mpr hx

theorem retain (ha : B ⊆ A) (hz : Y ⊆ Z) :
    compatibleRates f c h v ε A Z ⊆ compatibleRates f c h v ε B Y := by
  rintro _ ⟨⟨m,hg,rfl⟩,ht⟩
  exact ⟨⟨m,fun _ hx => hg _ (ha hx),rfl⟩,fun _ hx => ht _ (hz hx)⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.read_iff
#print axioms Kasumi.Impact.Atlas.ArcObserver.nominal
#print axioms Kasumi.Impact.Atlas.ArcObserver.scanned_finite
#print axioms Kasumi.Impact.Atlas.ArcObserver.received_finite
#print axioms Kasumi.Impact.Atlas.ArcObserver.retain
