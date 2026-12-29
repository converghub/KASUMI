import ImpactPopulationDecoder
import ImpactWindowFull
import ImpactReinforcedProfile
import ImpactRimProbe

/-! The two observed thermal germs and the mixed state for the reinforced cylindrical experiment. Both streams share these coordinates after the local entropy rescaling. -/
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

def pairOf (r : Rig) := traces (r.material true) (positive_solid r) r.o.rise
def stations (r : Rig) := Set.range (port (pairOf r))
def hidden (r : Rig) := Envelope.corner (pairOf r)
def flux (r : Rig) := (r.material true).Z r.o.d

theorem finite (r : Rig) : (stations r).Finite := finite_range _
theorem visible (r : Rig) (i : Bool) : port (pairOf r) i ∈ stations r := ⟨i,rfl⟩
theorem missing (r : Rig) : hidden r ∈ Observation.hidden positive (stations r) := by
  rw [Observation.hidden,(finite r).isClosed.closure_eq]
  refine ⟨corner_positive _,?_⟩
  rintro ⟨i,hi⟩
  exact outside (pairOf r) i hi

theorem positive_flux (r : Rig) : 0 < flux r := Fluid.Z_pos _ r.o.rise.le

theorem tight (v : Models r) (p : Plane) (hp : p ∈ positive) : TightAt 0 cone v.F p := by
  refine ⟨v.stable p hp,fun _ b _ _ hb => ?_⟩
  rw [zero_mul]
  exact pow_pos (norm_pos_iff.mpr hb) _

def sole (r : Rig) : Site := ⟨flux r,hidden r⟩
def mark (r : Rig) (e : Flow.Face Bool) (_ : Bool) :=
  if solidWave e then sole r else inactive

theorem first (i : Bool) (x : X) :
    Interface.rate (Reinforced.twinBody r S false i) x axis r.D = flux r := by
  rw [←Rail.plane_speed r true]
  apply Rail.pre_flux

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.finite
#print axioms Kasumi.Impact.Atlas.ArcObserver.visible
#print axioms Kasumi.Impact.Atlas.ArcObserver.missing
#print axioms Kasumi.Impact.Atlas.ArcObserver.positive_flux
#print axioms Kasumi.Impact.Atlas.ArcObserver.tight
#print axioms Kasumi.Impact.Atlas.ArcObserver.first
