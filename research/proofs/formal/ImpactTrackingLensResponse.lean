import ImpactTrackingLensChannels

/-! The physical lens response factors through the five caloric entries on the rectangle. The matrix uses the dimensionless shape relative to the chosen base half-width. -/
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

def rectangle (r : Rig) (f : Profile) (c : Arc) (S : Material) (hL : 0 < L)
    (T a b q : ℝ) :=
  report r f c S (moving r c (scale hL rectangular) a b) 0 T q

include hp

theorem shaped_total (hL : 0 < L) (g : Lens) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (q : ℝ) :
    Control.total (report r f c S (moving r c (scale hL g) a b) 0 T q) =
      matrixRead g c (rectangle r f c S hL T a b q) := by
  obtain ⟨hf,hd,hl,hs,hv⟩ := entries hp (scale hL g) hb hT ht q
  obtain ⟨hf',hd',hl',hs',hv'⟩ := entries hp (scale hL rectangular) hb hT ht q
  obtain ⟨h₀,h₁,h₂⟩ := rectangle_moments c
  rw [Control.total,matrixRead,rectangle,hf,hd,hl,hs,hv,hf',hd',hl',hs',hv']
  simp only [scale_integral,h₀,h₁,h₂]
  simp only [scale,rectangular]
  ring

theorem response (v : Models r) (hL : 0 < L) (g : Lens) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) :
    reading r f c S (scale hL g) T a b (heat v) =
      matrixRead g c (rectangle r f c S hL T a b (heat v)) :=
  (read_total hp v _ hb hT ht).trans (shaped_total hp hL g hb hT ht _)

theorem rectangle_storage (hL : 0 < L) (T a b q : ℝ) :
    (rectangle r f c S hL T a b q).last = (rectangle r f c S hL T a b q).first :=
  constant_storage hp _ _ _ _ _

theorem rectangle_closed (v : Models r) (hL : 0 < L) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) :
    Balance.Closed (rectangle r f c S hL T a b (heat v)) :=
  (laws hp v (sample _ hb hT ht)).2.2.2.1

theorem rectangle_laws (hL : 0 < L) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (q : ℝ) :
    let d := rectangle r f c S hL T a b q
    let B := L * blockMass r a b
    d.front = frontAmount r f c T a b q ∧
    d.drag = B * r.d.W^2 * (1-Real.exp (-2*T)) ∧
    d.fluid = B * r.d.α^2 * r.d.ν * T / 3 ∧
    d.solid = B * r.d.α^2 * (r.d.ν-r.d.k*T/2) * T * 7/3 ∧
    d.slip = B * r.d.ν * r.d.α * r.d.V * T :=
  flat hp hL hb hT ht q

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.shaped_total
#print axioms Kasumi.Impact.Atlas.TrackingLens.response
#print axioms Kasumi.Impact.Atlas.TrackingLens.rectangle_storage
#print axioms Kasumi.Impact.Atlas.TrackingLens.rectangle_closed
#print axioms Kasumi.Impact.Atlas.TrackingLens.rectangle_laws
