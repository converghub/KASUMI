import ImpactTrackingLensRates

/-! The material changes just one pair of chart integrals. Axial width and lens shape disappear from their values. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.Stability (heat Models curved arcBook)
open Rail.Window (report)
open Reinforced (Material experiment)

variable {r : Rig} {f : Profile} {c : Arc} {T L a b q : ℝ} {S : Material}
variable (hp : Every (Reinforced.Fits S) (Rim.mesh r f c))


def frontFloor (r : Rig) (f : Profile) (c : Arc) (T : ℝ) :=
  coldFront r f c T + 2*T*c.R * r.o.loss (r.material false).g.γ

def workCeiling (r : Rig) (f : Profile) (c : Arc) (T : ℝ) :=
  coldWork r f c T + 2*T*c.R * (2*Rail.stressRise r - r.o.loss (r.material false).g.γ)

include hp in
theorem front_work (g : Lens) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (q : ℝ) :
    let d := report r f c S (moving r c g (-(c.R/2)) (c.R/2)) 0 T q
    d.front = frontFloor r f c T + 2*T*c.R*q ∧ d.work = workCeiling r f c T - 2*T*c.R*q := by
  dsimp only
  rw [unchanged hp,Rail.Stability.arc_shift f c (sample g (span_band c) hT ht)]
  let φ := mask r c g T (-(c.R/2)) (c.R/2)
  change Rim.heats r f c φ 0 + (q-Rail.Stability.reference r)*Rail.Stability.exposure r φ = _ ∧
    Rim.work r f c φ - (q-Rail.Stability.reference r)*Rail.Stability.exposure r φ = _
  rw [Rim.heats_eq]
  unfold φ
  rw [shock_zero r f c g hT,work_zero r f c g hT,
    exposure_eq r c g hT (span_band c).ordered,frontFloor,workCeiling]
  constructor <;> ring

include hp in
theorem rectangle_front_work (hL : 0 < L) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (q : ℝ) :
    let d := report r f c S (Rail.AppMaterial.tracking r c L) 0 T q
    d.front = frontFloor r f c T + 2*T*c.R*q ∧ d.work = workCeiling r f c T - 2*T*c.R*q := by
  rw [←same_box hp hL hT ht q]
  exact front_work hp _ hT ht q

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.front_work
#print axioms Kasumi.Impact.Atlas.TrackingLens.rectangle_front_work
