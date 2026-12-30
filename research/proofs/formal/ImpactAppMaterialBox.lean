import ImpactMovingControl
import ImpactRimControl

/-! The actual observation walls follow the shock at speed D. The two axial faces stay at distance L from it for the whole open time interval. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.AppMaterial
open Coupled MeasureTheory Set PhaseAffine Control

def bounds (c : Rim.Arc) (L : ℝ) :=
  box ![-L,-2-c.R,-(c.R/2)] ![L,2,c.R/2] []

def tracking (r : Rig) (c : Rim.Arc) (L : ℝ) :=
  Boost.walls ![r.D,0,0] (bounds c L)

variable {r : Rig} {c : Rim.Arc} {T L : ℝ}

theorem spatial : Boost.SpatialWalls (bounds c L) :=
  Boost.spatial_box _ _ (by simp [Boost.SpatialWalls])

theorem geometry (x : X) :
    x ∈ cell (slab 0 T (tracking r c L)) ↔
    0 < x 0 ∧ x 0 < T ∧ |x 1 - r.D*x 0| < L ∧ -2-c.R < x 2 ∧ x 2 < 2 ∧ |x 3| < c.R/2 := by
  rw [tracking,Boost.slab_walls _ spatial]
  have x₁ : Fin.cases (0:ℝ) ![r.D,0,0] 1 = r.D := rfl
  have x₂ : Fin.cases (0:ℝ) ![r.D,0,0] 2 = (0:ℝ) := rfl
  have x₃ : Fin.cases (0:ℝ) ![r.D,0,0] 3 = (0:ℝ) := rfl
  simp [slab,bounds,box,cell,after_eq,before_eq,Boost.pull,x₁,x₂,x₃,abs_lt,and_assoc]

theorem moving (hL : 0 < L) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    Rim.Sample r c (tracking r c L) 0 T := by
  refine ⟨hT,Boost.moved_compact _ spatial (box_bounded _ _ _ _ _),?_,T/2,0,?_⟩
  · intro x hx
    obtain ⟨h₀,h₁,_,_,hy,hz⟩ := (geometry x).mp hx
    exact ⟨⟨h₀,(lt_div_iff₀' r.d.stiffness).mp (h₁.trans_le ht),hy⟩,hz⟩
  rw [geometry]
  simp [junction,hL,half_pos hT,half_lt_self hT,c.radius]
  all_goals linarith [c.radius]

theorem intersection (hL : 0 < L) {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) T) (hz : |z| < c.R/2) :
    Rim.crossing r c t z ∈ cell (slab 0 T (tracking r c L)) ∧
    level (Rim.graph c) (Rim.crossing r c t z) = 0 ∧
    level (Curved.shock r.D) (Rim.crossing r c t z) = 0 := by
  refine ⟨(geometry _).mpr ?_,Rim.common _ _ _ _⟩
  have hl : -2-c.R < Cylinder.height c.R z := by
    rw [Cylinder.height_eq c.R z hz]
    have h : Real.sqrt (c.R^2 - z^2) ≤ c.R :=
      Real.sqrt_le_iff.mpr ⟨c.radius.le,sub_le_self _ (sq_nonneg _)⟩
    linarith
  have hu : Cylinder.height c.R z < 2 := by linarith [Cylinder.height_lt c.R c.radius z]
  simp [Rim.crossing,ht.1,ht.2,hL,hl,hu,hz]

end Kasumi.Impact.Atlas.Rail.AppMaterial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.spatial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.geometry
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.moving
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.intersection
