import ImpactAppMaterial
import ImpactCylinderRimLaws

/-! The lens is translated with the shock in the laboratory. No constraint on axial speed. The transverse interval may be asymmetric within the central strip of the circular surface. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

def travel (r : Rig) : Vec := ![r.D,0,0]
def moving (r : Rig) (c : Arc) (g : Lens) (a b : ℝ) :=
  Boost.walls (travel r) (lensWalls g c a b)
def mask (r : Rig) (c : Arc) (g : Lens) (T a b : ℝ) :=
  Control.unit (slab 0 T (moving r c g a b))

variable {r : Rig} {c : Arc} {T L a b : ℝ}

def scale (hL : 0 < L) (g : Lens) : Lens :=
  ⟨fun y => L * g.span y,contDiff_const.mul g.smooth,fun y => mul_pos hL (g.positive y)⟩

theorem pull_lab (r : Rig) (x : X) :
    Boost.pull (travel r) x 0 = x 0 ∧ Boost.pull (travel r) x 1 = x 1 - r.D*x 0 ∧
    Boost.pull (travel r) x 2 = x 2 ∧ Boost.pull (travel r) x 3 = x 3 := by
  refine ⟨Boost.pull_time _ _,rfl,?_,?_⟩
  · change x 2 - 0*x 0 = x 2
    ring
  change x 3 - 0*x 0 = x 3
  ring

theorem moving_mem (g : Lens) (x : X) :
    x ∈ cell (slab 0 T (moving r c g a b)) ↔ x 0 ∈ Ioo 0 T ∧
      x 2 ∈ Ioo (-2-c.R) 2 ∧ x 3 ∈ Ioo a b ∧ |x 1 - r.D*x 0| < g.span (x 2) := by
  obtain ⟨ht,hx,hy,hz⟩ := pull_lab r x
  rw [moving,Boost.slab_walls _ (lens_spatial _ _),mem_preimage,lens_mem,ht,hx,hy,hz,abs_lt]
  rfl

theorem as_pull (g : Lens) :
    mask r c g T a b = lensTest g c T a b ∘ Boost.pull (travel r) :=
  Boost.unit_slab _ (lens_spatial _ _) _ _

theorem sample (g : Lens) (hb : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    Rim.Sample r c (moving r c g a b) 0 T := by
  refine ⟨hT,Boost.moved_compact _ (lens_spatial c g) (lens_compact c g),?_,T/2,(a+b)/2,?_⟩
  · intro x hx
    obtain ⟨h₀,h₁,h₂,_⟩ := (moving_mem g x).mp hx
    exact ⟨⟨h₀.1,(lt_div_iff₀' r.d.stiffness).mp (h₀.2.trans_le ht),h₁.2⟩, band_core hb h₂⟩
  rw [moving_mem]
  simp [Rail.junction,g.positive]
  repeat' constructor
  all_goals linarith [hb.ordered,c.radius]

theorem crossing (g : Lens) (hb : Band c a b) {t z : ℝ} (ht : t ∈ Ioo 0 T)
    (hz : z ∈ Ioo a b) :
    Rim.crossing r c t z ∈ cell (slab 0 T (moving r c g a b)) ∧
    level (Rim.graph c) (Rim.crossing r c t z) = 0 ∧
    level (shock r.D) (Rim.crossing r c t z) = 0 := by
  refine ⟨(moving_mem _ _).mpr ?_,Rim.common _ _ _ _⟩
  have hl : -2-c.R < Cylinder.height c.R z := by
    rw [Cylinder.height_eq c.R z (band_core hb hz)]
    have h : Real.sqrt (c.R^2-z^2) ≤ c.R :=
      Real.sqrt_le_iff.mpr ⟨c.radius.le,sub_le_self _ (sq_nonneg _)⟩
    linarith
  have hu : Cylinder.height c.R z < 2 := by linarith [Cylinder.height_lt c.R c.radius z]
  simp [Rim.crossing,ht.1,ht.2,hz.1,hz.2,hl,hu,g.positive]

theorem scale_integral (hL : 0 < L) (g : Lens) (c : Arc) (F : ℝ → ℝ) :
    sectionMoment (scale hL g) c F = L * sectionMoment g c F := by
  rw [sectionMoment,sectionMoment,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ Ioo (-2-c.R) 2
  · simp [hy,scale,mul_assoc]
  simp [hy]

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.pull_lab
#print axioms Kasumi.Impact.Atlas.TrackingLens.moving_mem
#print axioms Kasumi.Impact.Atlas.TrackingLens.as_pull
#print axioms Kasumi.Impact.Atlas.TrackingLens.sample
#print axioms Kasumi.Impact.Atlas.TrackingLens.crossing
#print axioms Kasumi.Impact.Atlas.TrackingLens.scale_integral
