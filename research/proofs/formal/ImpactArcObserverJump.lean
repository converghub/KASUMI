import ImpactArcObserverSite

/-! The physical tagged fronts themselves supply the marks. No postulated shock dissipation or split is used. -/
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

open Reinforced (twinBody label)
open Rail (factor factor_pos)
variable (i : Bool) (x : X) (hy : x 2 < 2) (v : Models r)

theorem discontinuity (h : MaterialConditions r w S) :
    Interface.SolidFront (twinBody r S false i) (twinBody r S true i) x axis r.D
      (lawFor v (factor_pos i x hy)) (label r i x false) (label r i x true) := by
  have h₁ := Rail.Stability.front v r.d (Rail.initial r) i x hy
  rw [Rail.plane_speed,Rail.branch_speed,(r.fits true).r] at h₁
  exact Reinforced.solid_front (h.solid false i) (h.solid true i) h₁

include hy in
theorem station (r : Rig) (S : Material) (j : Bool) :
    encode (factor i x) (Interface.volume (twinBody r S j i) x,label r i x j) ∈ stations r := by
  refine ⟨j,?_⟩
  change _ = encode (factor i x) ((Rail.phase r true j).ρ⁻¹,
    Rail.entropy (Rail.phase r true j) (factor i x))
  rw [at_station _ (factor_pos i x hy)]
  cases j <;> rfl

include hy in
theorem sample_site (r : Rig) (S : Material) :
    sample (twinBody r S false i) (twinBody r S true i) x axis r.D 1 (factor i x)
      (label r i x false) (label r i x true) = sole r := by
  rw [sample,Interface.Germ.mixed,first,abs_of_pos (positive_flux r),one_mul,
    if_pos (positive_flux r).le]
  congr 1
  exact cross_tag (a := r.material true) (hd := r.o.rise) (hp := positive_solid r)
    (factor_pos i x hy)

theorem split_site (S : Material) :
    split (twinBody r S false i) (twinBody r S true i) x axis r.D 1
      (label r i x false) (label r i x true) (lawFor v (factor_pos i x hy)) =
      rate r (Rail.Stability.heat v) := by
  simp only [Calorimetry.split,Interface.isentropic,Interface.heating,first,if_pos (positive_flux r).le]
  rw [rate,←Rail.stress_power r true]
  exact congrArg₂ (fun a b => Flow.physical 1 a b 0 0 0)
    (measured_work v (factor_pos i x hy)) (measured_heat v (factor_pos i x hy))

include hy in
theorem reading (h : MaterialConditions r w S) :
    Reading (stations r) v.stable (shock r.D) x (twinBody r S false i)
      (twinBody r S true i) (rate r (Rail.Stability.heat v)) (sole r) := by
  rw [←sample_site i x hy r S,←split_site i x hy v S]
  exact Reading.solid (Curved.shock_frame r.D x) (factor_pos i x hy)
    (station i x hy r S false) (station i x hy r S true) (discontinuity i x hy v h)

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.discontinuity
#print axioms Kasumi.Impact.Atlas.ArcObserver.station
#print axioms Kasumi.Impact.Atlas.ArcObserver.sample_site
#print axioms Kasumi.Impact.Atlas.ArcObserver.split_site
#print axioms Kasumi.Impact.Atlas.ArcObserver.reading
