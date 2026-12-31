import ImpactCylinderRimFlight

/-! A positive C¹ half-width defines an axial chamber. The two graph
walls meet neither each other nor the stationary shock. A single reading
is the measured caloric flux minus the reversible work over that chamber. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

structure Lens where
  span : ℝ → ℝ
  smooth : ContDiff ℝ 1 span
  positive : ∀ y, 0 < span y

def rectangular : Lens := ⟨fun _ => 1,contDiff_const,fun _ => one_pos⟩

def capGraph (g : Lens) (s : ℝ) : Graph :=
  ⟨1,fun y => s * g.span (y 1),contDiff_const.mul (g.smooth.comp (contDiff_apply ℝ ℝ 1))⟩

def caps (g : Lens) : List Wall :=
  [⟨capGraph g (-1),1,.inl rfl⟩,⟨capGraph g 1,-1,.inr rfl⟩]

def lensWalls (g : Lens) (c : Arc) (a b : ℝ) :=
  lower 2 (-2-c.R) :: upper 2 2 :: lower 3 a :: upper 3 b :: caps g

def lensTest (g : Lens) (c : Arc) (T a b : ℝ) := Control.unit (slab 0 T (lensWalls g c a b))
def coMoving (g : Lens) (c : Arc) (v : Vec) (T a b : ℝ) :=
  slab 0 T (Boost.walls v (lensWalls g c a b))

def thermalRead (g : Lens) (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T a b : ℝ) :=
  let q := flight r f c v
  let J := traction r f c v
  let ws := coMoving g c v T a b
  net q current ws (fun _ => 1) - Flow.work q J (Control.unit ws)

variable (g : Lens) {a b T : ℝ}

theorem lens_spatial : Boost.SpatialWalls (lensWalls g c a b) := by
  simp only [lensWalls,caps,Boost.spatial_cons,lower,upper,plane,capGraph]
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by simp [Boost.SpatialWalls]⟩

theorem inside_caps (x : X) : x ∈ cell (caps g) ↔ x 1 ∈ Ioo (-g.span (x 2)) (g.span (x 2)) := by
  have hp : project 1 x 1 = x 2 := rfl
  simp [caps,cell,site,side,level,capGraph,hp,sub_pos]
  intro _
  constructor <;> intro he <;> linarith

theorem lens_mem (x : X) : x ∈ cell (slab 0 T (lensWalls g c a b)) ↔
    x 0 ∈ Ioo 0 T ∧ x 2 ∈ Ioo (-2-c.R) 2 ∧ x 3 ∈ Ioo a b ∧
      x 1 ∈ Ioo (-g.span (x 2)) (g.span (x 2)) := by
  simp only [slab,lensWalls,cell,after_eq,before_eq,mem_inter_iff,mem_setOf_eq,
    inside_caps,mem_Ioo,and_assoc]

theorem lens_compact : IsCompact (closure (cell (slab 0 T (lensWalls g c a b)))) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -2-c.R) (b := (2:ℝ))).exists_bound_of_continuousOn
    g.smooth.continuous.continuousOn
  apply (box_bounded 0 T ![-K,-2-c.R,a] ![K,2,b] []).of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  obtain ⟨ht,hy,hz,hu⟩ := (lens_mem c g x).mp hx
  have he : g.span (x 2) ≤ K := (le_abs_self _).trans (hK _ (Ioo_subset_Icc_self hy))
  simp [slab,box,cell,after_eq,before_eq,ht.1,ht.2,hy.1,hy.2,hz.1,hz.2,
    lt_of_le_of_lt (neg_le_neg he) hu.1,hu.2.trans_le he]

variable {r c}

theorem lens_heat (h : Band c a b) (ht : T ≤ r.d.ν/r.d.k) :
    thermalRead g r f c v T a b = ∑ k, Rail.heats r f (lensTest g c T a b) k := by
  have hk := Boost.moved_compact v (lens_spatial c g (a := a) (b := b))
    (lens_compact c g (T := T))
  have ha : cell (slab 0 T (lensWalls g c a b)) ⊆ Rim.domain r c := by
    intro x hx
    obtain ⟨h₀,h₁,h₂,_⟩ := (lens_mem c g x).mp hx
    exact ⟨⟨h₀.1,(lt_div_iff₀' r.d.stiffness).mp (h₀.2.trans_le ht),h₁.2⟩,band_core h h₂⟩
  have hu : Flow.CoupledLaw (flight r f c v) (traction r f c v) (cell (coMoving g c v T a b)) := by
    rw [coMoving,Boost.slab_walls v (lens_spatial c g)]
    exact Boost.coupled v (spatial r f c) (Rim.restricted _ _ _ ha)
  have he := (five_flux hk (smooth_flight r f c v) hu (flight_measurable r f c v)).1
  rw [Boost.unit_slab v (lens_spatial c g)] at he
  simp only [flight,traction,Boost.heats_mesh v (spatial r f c)] at he
  rw [thermalRead,coMoving,Boost.unit_slab v (lens_spatial c g)]
  refine he.trans ?_
  exact congrArg (fun u : Fin 5 → ℝ => ∑ k, u k) (Rim.heats_eq _ _ _ _)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.lens_spatial
#print axioms Kasumi.Impact.Atlas.Cylinder.inside_caps
#print axioms Kasumi.Impact.Atlas.Cylinder.lens_mem
#print axioms Kasumi.Impact.Atlas.Cylinder.lens_compact
#print axioms Kasumi.Impact.Atlas.Cylinder.lens_heat
