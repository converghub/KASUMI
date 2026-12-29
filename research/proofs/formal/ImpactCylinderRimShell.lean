import ImpactCylinderRimOptimal

/-! Energy through a common family of chambers. The lower wall is fixed
by a known upper radius. It is independent of the unknown tension and radius.
The coordinates still track the body. Only scalar readings are supplied. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

variable {r c} {a b T : ℝ} {d : Arc}

theorem enlarge_band (h : Band c a b) (hd : c.R ≤ d.R) : Band d a b :=
  ⟨by linarith [h.left],by linarith [h.right],h.ordered⟩

theorem masked_cut (h : Band c a b) (hd : c.R ≤ d.R) (r : Rig) (T : ℝ) (y : Vec) :
    face (Rim.graph c) y ∈ cell (slab 0 T (sides r d T a b)) ↔
    face (Rim.graph c) y ∈ cell (slab 0 T (sides r c T a b)) := by
  rw [band_cut h]
  have h₀ : face (Rim.graph c) y 0 = y 0 := ins_other 2 _ y 0
  have h₁ : face (Rim.graph c) y 1 = y 1 := ins_other 2 _ y 1
  simp [sides,slab,box,cell,after_eq,before_eq,h₀,h₁,Rim.face_y,Rim.face_z,
    footprint_iff,base]
  by_cases hz : y 2 ∈ Ioo a b
  · have hl : -2-d.R < height c.R (y 2) := by
      rw [height_eq c.R _ (band_core h hz)]
      change -2-d.R < -1-root c (y 2)
      linarith [root_upper c (y 2)]
    have hu : height c.R (y 2) < 2 := by linarith [height_lt c.R c.radius (y 2)]
    simp only [hz.1,hz.2,hl,hu]
    tauto
  simp only [mem_Ioo] at hz
  tauto

def shellFlux (r : Rig) (f : Profile) (c d : Arc) (v : Vec) (T a b : ℝ) :=
  net (flight r f c v) (Flow.summed .energy) (window r d v T a b) (fun _ => 1)

theorem shell_formula (h : Band c a b) (hd : c.R ≤ d.R) (hT : 0 < T)
    (ht : T ≤ r.d.ν / r.d.k) :
    shellFlux r f c d v T a b =
      4*T*Rim.gap c*((b-a)*v 1 + (root c b-root c a)*v 2) := by
  have hx := band_sample (enlarge_band h hd) hT ht
  have hk := Boost.moved_compact v band_spatial hx.compact
  have ha : cell (window r d v T a b) ⊆ strip r c v := by
    rw [window_frame]
    apply preimage_mono
    intro z hz
    have hl := (hx.inside hz).1
    simp [sides,slab,box,cell,after_eq,before_eq] at hz
    obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := hz
    exact ⟨hl,band_core h ⟨h₁,h₂⟩⟩
  obtain ⟨_,_,he⟩ := surface_cell (smooth_flight r f c v) (flight_conserves r f c v) hk ha
  simp only [films,Fintype.sum_bool,← two_mul] at he
  have hu (y : Vec) :
      Control.unit (window r d v T a b) (face (graph (moving c.R c.radius v)) y) =
      Control.unit (window r c v T a b) (face (graph (moving c.R c.radius v)) y) := by
    classical
    simp only [Control.unit,window_frame,indicator_apply,mem_preimage,moving_face]
    exact if_congr (masked_cut h hd r T (Boost.chart v 2 y)) rfl rfl
  have hz : shellFlux r f c d v T a b = 2*bandWork c v T a b := by
    refine he.trans (congrArg (2 * ·) ?_)
    rw [← integrate_energy v r hT h]
    exact integral_congr_ae (Eventually.of_forall fun y => congrArg (_ * ·) (hu y))
  rw [hz,bandWork]
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.enlarge_band
#print axioms Kasumi.Impact.Atlas.Cylinder.masked_cut
#print axioms Kasumi.Impact.Atlas.Cylinder.shell_formula
