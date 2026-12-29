import ImpactCylinderRimDefect
import ImpactRimEntropy

/-! The translated eight-region example uses the transported physical loads,
including their power. The original material tag is invariant. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def flight := Boost.mesh v (Rim.mesh r f c)
def traction := Boost.loads v (Rim.loads r f c)
def strip := Boost.pull v ⁻¹' Rim.domain r c

def films (_ : Bool) : Surface.Layer (Flow.State Bool) :=
  ⟨moving c.R c.radius v, isotropic (moving c.R c.radius v) c.σ, Rim.tag⟩

theorem spatial : Boost.Spatial (Rim.mesh r f c) := by
  change (1:Slot) ≠ 0 ∧ _ ∧ _
  have h (b : Bool) : Boost.Spatial (Rim.stack r f c b) :=
    ⟨by decide,⟨show (2 : Slot) ≠ 0 by decide,trivial,trivial⟩,⟨by decide,trivial,trivial⟩⟩
  exact ⟨by decide,h _,h _⟩

theorem smooth_flight : Flow.SmoothFlux (flight r f c v) :=
  Boost.smooth_mesh _ (Rim.smooth r f c)

theorem flight_law : Flow.CoupledLaw (flight r f c v) (traction r f c v) (strip r c v) :=
  Boost.coupled _ (spatial r f c) (Rim.law r f c)

theorem flight_distribution :
    Flow.Distribution (flight r f c v) (traction r f c v) (strip r c v) :=
  Flow.distributional (smooth_flight r f c v) (flight_law r f c v)

theorem flight_measurable : Flow.MeasurableHeat (flight r f c v) (traction r f c v) :=
  Boost.measurable_heat _ (spatial r f c) (Rim.measurable r f c)

theorem pull_origin : Boost.pull v 0 = 0 := by
  funext a
  simp [Boost.pull]

theorem tag_frame (m : Flow.State Bool) : Rim.tag (Boost.state v m) = Rim.tag m := by
  simp only [Rim.tag,Boost.state,Boost.body,Function.comp_apply,pull_origin]

theorem films_frame : films c v = transportLayer v ∘ Rim.membranes c := by
  have ht : Rim.tag ∘ Boost.state (-v) = Rim.tag := funext (tag_frame _)
  funext n
  simp only [Function.comp_apply,Rim.membranes,transportLayer,Rim.energy,transport_isotropic,ht]
  rfl

theorem films_present : presents (flight r f c v) (films c v) (strip r c v) := by
  rw [films_frame]
  exact transported_presents _ (spatial r f c) (Rim.presents r f c _)

theorem films_attached : OnEdges (Attached (traction r f c v) (films c v))
    (flight r f c v) (strip r c v) := by
  rw [films_frame]
  exact (attached_frame_iff v (spatial r f c)).mpr (Rim.attached r f c _)

theorem flight_conserves : Conserves (flight r f c v) (films c v) (strip r c v) := by
  rw [films_frame]
  exact (conserves_frame_iff v (spatial r f c) (Rim.smooth r f c)).mpr (Rim.conserved r f c)

theorem flight_sum {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ strip r c v) :
    let S := moving c.R c.radius v
    let E := isotropic S c.σ
    let q := flight r f c v
    (∫ x, Wedge.work φ (readout q (Flow.summed .mass)) x) = 0 ∧
    (∀ a, (∫ x, Wedge.work φ (readout q (Flow.summed (.impulse a))) x) +
      2 * pairing S (momentumFlow E a) φ = 0) ∧
    (∫ x, Wedge.work φ (readout q (Flow.summed .energy)) x) + 2 * pairing S (energyFlow E) φ = 0 := by
  simpa only [films,Fintype.sum_bool,two_mul] using flight_conserves r f c v φ hp hs

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.spatial
#print axioms Kasumi.Impact.Atlas.Cylinder.smooth_flight
#print axioms Kasumi.Impact.Atlas.Cylinder.flight_law
#print axioms Kasumi.Impact.Atlas.Cylinder.flight_distribution
#print axioms Kasumi.Impact.Atlas.Cylinder.flight_measurable
#print axioms Kasumi.Impact.Atlas.Cylinder.pull_origin
#print axioms Kasumi.Impact.Atlas.Cylinder.tag_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.films_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.films_present
#print axioms Kasumi.Impact.Atlas.Cylinder.films_attached
#print axioms Kasumi.Impact.Atlas.Cylinder.flight_conserves
#print axioms Kasumi.Impact.Atlas.Cylinder.flight_sum
