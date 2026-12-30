import ImpactCylinderRimPower
import ImpactCylinderRimNet

/-! Rectangles in the time and axial coordinates and open subarcs in the
transverse coordinate. Every such control chamber cuts the shock and
the circular surface, even if it excludes the symmetry plane. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

structure Band (c : Arc) (a b : ℝ) : Prop where
  left : -(c.R/2) ≤ a
  right : b ≤ c.R/2
  ordered : a < b

variable {c r v} {a b T : ℝ}

theorem band_core (h : Band c a b) {z : ℝ} (hz : z ∈ Ioo a b) : |z| < c.R/2 :=
  abs_lt.mpr ⟨h.left.trans_lt hz.1,hz.2.trans_le h.right⟩

def sides (r : Rig) (c : Arc) (T a b : ℝ) :=
  box ![r.D*(T/2)-1,-2-c.R,a] ![r.D*(T/2)+1,2,b] []

def window (r : Rig) (c : Arc) (v : Vec) (T a b : ℝ) :=
  slab 0 T (Boost.walls v (sides r c T a b))

theorem band_spatial : Boost.SpatialWalls (sides r c T a b) :=
  Boost.spatial_box _ _ (by simp [Boost.SpatialWalls])

theorem window_frame : cell (window r c v T a b) =
    Boost.pull v ⁻¹' cell (slab 0 T (sides r c T a b)) :=
  Boost.slab_walls v band_spatial _ _

theorem band_sample (h : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    Rim.Sample r c (sides r c T a b) 0 T := by
  refine ⟨hT,box_bounded _ _ _ _ _,?_,T/2,(a+b)/2,?_⟩
  · intro z hz
    simp [sides,slab,box,cell,after_eq,before_eq] at hz
    obtain ⟨h₁,h₂,_,_,_,h₃,h₄,h₅⟩ := hz
    exact ⟨⟨h₁,(lt_div_iff₀' r.d.stiffness).mp (h₂.trans_le ht),h₃⟩,
      band_core h ⟨h₄,h₅⟩⟩
  simp [Rail.junction,sides,slab,box,cell,after_eq,before_eq]
  repeat' constructor
  all_goals linarith [h.ordered,c.radius]

theorem band_contains (h : Band c a b) (hT : 0 < T) {z : ℝ} (hz : z ∈ Ioo a b) :
    cross r c v (T/2) z ∈ cell (window r c v T a b) := by
  rw [window_frame,mem_preimage,cross,Boost.pull_neg]
  have hl : -2-c.R < height c.R z := by
    rw [height_eq c.R z (band_core h hz)]
    have he := Real.sqrt_le_iff.mpr ⟨c.radius.le,sub_le_self (c.R^2) (sq_nonneg z)⟩
    linarith
  have hu : height c.R z < 2 := by linarith [height_lt c.R c.radius z]
  simp [Rim.crossing,sides,slab,box,cell,after_eq,before_eq,hz.1,hz.2,hl,hu]
  all_goals linarith

def footprint (r : Rig) (T : ℝ) : Set (Fin 2 → ℝ) := Set.pi univ
  ![Ioo 0 T, Ioo (r.D*(T/2)-1) (r.D*(T/2)+1)]

theorem footprint_iff (y : Fin 2 → ℝ) : y ∈ footprint r T ↔
    (0 < y 0 ∧ y 0 < T) ∧ r.D*(T/2)-1 < y 1 ∧ y 1 < r.D*(T/2)+1 := by
  simp +decide [footprint,Set.mem_pi,Fin.forall_fin_succ,and_assoc]

theorem footprint_volume (r : Rig) (hT : 0 < T) : volume.real (footprint r T) = T*2 := by
  have h : r.D*(T/2)+1 - (r.D*(T/2)-1) = 2 := by ring
  simp [Measure.real,footprint,volume_pi_pi,Fin.prod_univ_two,Real.volume_Ioo,h,
    ENNReal.toReal_ofReal hT.le]

def base (y : Vec) : Fin 2 → ℝ := ![y 0,y 1]

theorem band_cut (h : Band c a b) (r : Rig) (T : ℝ) (y : Vec) :
    face (Rim.graph c) y ∈ cell (slab 0 T (sides r c T a b)) ↔
      y 2 ∈ Ioo a b ∧ base y ∈ footprint r T := by
  have h₀ : face (Rim.graph c) y 0 = y 0 := ins_other 2 _ y 0
  have h₁ : face (Rim.graph c) y 1 = y 1 := ins_other 2 _ y 1
  simp [sides,slab,box,cell,after_eq,before_eq,h₀,h₁,Rim.face_y,Rim.face_z,
    footprint_iff,base]
  by_cases hz : y 2 ∈ Ioo a b
  · have hl : -2-c.R < height c.R (y 2) := by
      rw [height_eq c.R _ (band_core h hz)]
      have he := Real.sqrt_le_iff.mpr ⟨c.radius.le,sub_le_self (c.R^2) (sq_nonneg (y 2))⟩
      linarith
    have hu : height c.R (y 2) < 2 := by linarith [height_lt c.R c.radius (y 2)]
    simp only [hz.1,hz.2,hl,hu]
    tauto
  simp only [mem_Ioo] at hz
  tauto

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.band_core
#print axioms Kasumi.Impact.Atlas.Cylinder.band_spatial
#print axioms Kasumi.Impact.Atlas.Cylinder.window_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.band_sample
#print axioms Kasumi.Impact.Atlas.Cylinder.band_contains
#print axioms Kasumi.Impact.Atlas.Cylinder.footprint_iff
#print axioms Kasumi.Impact.Atlas.Cylinder.footprint_volume
#print axioms Kasumi.Impact.Atlas.Cylinder.band_cut
