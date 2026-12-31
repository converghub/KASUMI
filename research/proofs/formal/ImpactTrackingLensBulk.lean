import ImpactTrackingLensGeometry

/-! Shearing the volume integral to the frame of the wave preserves all four coordinate measures. The profiles in time and height are independent of the axial translation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}

theorem layer_integral (V : Flow.State Bool → Scalar) (F G : ℝ → ℝ) (h : a < b)
    (hi : Nice (bulk (Rail.mesh r f) V))
    (hv : ∀ k x, V (select (Rail.stack r f k) x) x =
      Rail.density r k * G (x 0) * F (x 2)) :
    Flow.component (Rail.mesh r f) V (mask r c g T a b) =
      sectionScale r T a b G * sectionMoment g c F := by
  let u := bulk (Rail.mesh r f) V
  let v := travel r
  let z := fun x => u (Boost.pull (-v) x)
  have hz : Nice z := hi.comp (Boost.pull_smooth _).continuous
  have he (x : X) : z x = axialDensity r (x 1) * G (x 0) * F (x 2) := by
    let y := Boost.pull (-v) x
    have hx := pull_lab r y
    rw [show Boost.pull (travel r) y = x from Boost.pull_neg _ _] at hx
    obtain ⟨ht,h₁,h₂,_⟩ := hx
    change bulk (Rail.mesh r f) V y = _
    simp only [bulk,Rail.mesh,select,Curved.shock_level,axialDensity,h₁,ht,h₂]
    split <;> exact hv _ y
  refine Eq.trans ?_ (section_integral r c g h hz he)
  rw [← Boost.pull_integral v (fun x => z x * lensTest g c T a b x)]
  change (∫ x, u x * mask r c g T a b x) = _
  simp only [as_pull,Function.comp_apply,z,v,Boost.pull_cancel]

theorem drag (h : a < b) :
    Rail.heats r f (mask r c g T a b) 1 =
      sectionScale r T a b (driftWeight r) * sectionMoment g c driftZone := by
  apply layer_integral r f c g Coupled.drag _ _ h (select_nice (Rail.drag_nice r f))
  intro k x
  rw [vertical_drag,driftZone,driftWeight]
  split <;> ring

theorem viscous (h : a < b) :
    Flow.component (Rail.mesh r f) (fun m => Coupled.loss m j) (mask r c g T a b) =
      sectionScale r T a b (layerWeight r j) * sectionMoment g c (lossZone j) :=
  layer_integral r f c g _ _ _ h (select_nice (Rail.loss_nice r f j)) fun k => vertical_loss r f k j

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.layer_integral
#print axioms Kasumi.Impact.Atlas.TrackingLens.drag
#print axioms Kasumi.Impact.Atlas.TrackingLens.viscous
