import ImpactArcObserverReadings

/-! Every informative signed reading gives a closed interval in the heat rate. A zero-aperture reading is redundant on a feasible record. The two endpoints are treated separately to preserve strict inequalities at thermodynamic bounds. -/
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

def active (Z : Set (Report (scene f c h v))) :=
  {z ∈ Z | aperture f c h v z.1 ≠ 0}

def midpoint (z : Report (scene f c h v)) :=
  (z.2 - intercept f c h v z.1) / aperture f c h v z.1
def low (ε : ℝ) (z : Report (scene f c h v)) :=
  midpoint f c h v z - ε / |aperture f c h v z.1|
def high (ε : ℝ) (z : Report (scene f c h v)) :=
  midpoint f c h v z + ε / |aperture f c h v z.1|

theorem rescale {a : ℝ} (ha : a ≠ 0) (b d : ℝ) :
    |b + a * q - d| ≤ ε ↔
      q ∈ Icc ((d-b)/a - ε/|a|) ((d-b)/a + ε/|a|) := by
  rw [show b+a*q-d = a*(q-(d-b)/a) by rw [mul_sub,mul_div_cancel₀ _ ha]; ring,
    abs_mul,←le_div_iff₀' (abs_pos.mpr ha),abs_le,mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

theorem strip_interval {z : Report (scene f c h v)}
    (hz : z ∈ active f c h v Z) :
    strip f c h v ε z = Icc (low f c h v ε z) (high f c h v ε z) := by
  ext t
  exact rescale hz.2 _ _

theorem filter_record (hn : (compatibleRates f c h v ε A Z).Nonempty)
    (hq : q ∈ rates v A)
    (hl : ∀ z ∈ active f c h v Z, low f c h v ε z ≤ q)
    (hu : ∀ z ∈ active f c h v Z, q ≤ high f c h v ε z) :
    q ∈ compatibleRates f c h v ε A Z := by
  obtain ⟨t,_,ht⟩ := hn
  refine ⟨hq,fun z hz => ?_⟩
  by_cases ha : aperture f c h v z.1 = 0
  · have he := ht z hz
    simpa only [strip,mem_setOf_eq,ha,zero_mul] using he
  have hZ : z ∈ active f c h v Z := ⟨hz,ha⟩
  rw [strip_interval f c h v hZ]
  exact ⟨hl z hZ,hu z hZ⟩

theorem active_finite (hz : Z.Finite) : (active f c h v Z).Finite :=
  hz.subset (fun _ hx => hx.1)

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.rescale
#print axioms Kasumi.Impact.Atlas.ArcObserver.strip_interval
#print axioms Kasumi.Impact.Atlas.ArcObserver.filter_record
#print axioms Kasumi.Impact.Atlas.ArcObserver.active_finite
