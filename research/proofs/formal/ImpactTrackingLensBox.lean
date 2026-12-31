import ImpactTrackingLensResponse

/-! A rectangle encoded by two constant lens caps agrees with the conventional six moving walls. For a spatial frame and a smooth current, all closed-slab readings depend only on the observed open cell. -/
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

open Rail.AppMaterial (tracking bounds)

theorem span_band (c : Arc) : Band c (-(c.R/2)) (c.R/2) :=
  ⟨le_rfl,le_rfl,by linarith [c.radius]⟩

theorem flat_cell (hL : 0 < L) (r : Rig) (c : Arc) :
    cell (moving r c (scale hL rectangular) (-(c.R/2)) (c.R/2)) =
      cell (tracking r c L) := by
  rw [moving,tracking,Boost.cell_walls _ (lens_spatial _ _),
    Boost.cell_walls _ Rail.AppMaterial.spatial]
  ext x
  simp [lensWalls,cell,inside_caps,scale,rectangular,bounds,box,after_eq,before_eq]
  tauto

variable {ws ys : List Wall}

theorem slab_equivalent {I : Type} [Fintype I] {p : Flow.Mesh I} (J : Flow.Loads I)
    (hs : Boost.Spatial p) (hc : Flow.SmoothFlux p)
    (hw : Boost.SpatialWalls ws) (hy : Boost.SpatialWalls ys) (he : cell ws = cell ys)
    (hT : 0 < T) (hk : IsCompact (closure (cell (slab 0 T ws)))) :
    Control.ledger p J ws 0 T = Control.ledger p J ys 0 T := by
  have ha : cell (slab 0 T ws) = cell (slab 0 T ys) := by rw [slab_domain,he,slab_domain]
  have hu : Control.unit (slab 0 T ws) = Control.unit (slab 0 T ys) := by rw [Control.unit,ha];rfl
  have hz {w : Wall} {t : ℝ} (hw' : w.g = Control.plane 0 t) :
      slice p current ws w = slice p current ys w := by
    rw [Boost.slice_integral hs hw' hw,Boost.slice_integral hs hw' hy,he]
  have hl := hz (show (lower 0 0).g = Control.plane 0 0 from rfl)
  have hr := hz (show (upper 0 T).g = Control.plane 0 T from rfl)
  have hn : net p current (slab 0 T ws) (fun _ => 1) =
      net p current (slab 0 T ys) (fun _ => 1) := by
    rw [exact_flux (Flow.smooth_heat hc) hk,hu]
    exact (exact_flux (Flow.smooth_heat hc) (ha ▸ hk)).symm
  rw [faces_of_slab _ _ hT,faces_of_slab _ _ hT,hl,hr] at hn
  simp only [Control.ledger,hu,hl,hr,add_left_cancel hn]

include hp in
theorem same_box (hL : 0 < L) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (q : ℝ) :
    rectangle r f c S hL T (-(c.R/2)) (c.R/2) q =
      report r f c S (tracking r c L) 0 T q := by
  rw [rectangle,unchanged hp,unchanged hp]
  exact slab_equivalent _ (spatial r f c) (Rim.smooth r f c)
    (Boost.spatial_walls _ (lens_spatial _ _)) (Boost.spatial_walls _ Rail.AppMaterial.spatial)
    (flat_cell hL r c) hT (sample _ (span_band c) hT ht).compact

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.span_band
#print axioms Kasumi.Impact.Atlas.TrackingLens.flat_cell
#print axioms Kasumi.Impact.Atlas.TrackingLens.slab_equivalent
#print axioms Kasumi.Impact.Atlas.TrackingLens.same_box
