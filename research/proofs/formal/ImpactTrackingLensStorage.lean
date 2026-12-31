import ImpactTrackingLensGeometry

/-! Caloric storage on any translated section with stationary shape. A spatial translation at each endpoint preserves the measure, even though the velocity, energy flux and deformation may differ. -/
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

variable {ws : List Wall} {w : Wall} {t : ℝ}

def Stationary (ws : List Wall) : Prop :=
  ∀ (x z : X), x 1 = z 1 → x 2 = z 2 → x 3 = z 3 → (x ∈ cell ws ↔ z ∈ cell ws)

theorem lens_stationary : Stationary (lensWalls g c a b) := by
  intro x z h₁ h₂ h₃
  simp only [lensWalls,cell,mem_inter_iff,after_eq,before_eq,mem_setOf_eq,
    inside_caps,h₁,h₂,h₃]

theorem box_stationary : Stationary (Rail.AppMaterial.bounds c L) := by
  intro x z h₁ h₂ h₃
  simp only [Rail.AppMaterial.bounds,box,cell,mem_inter_iff,after_eq,before_eq,mem_setOf_eq,h₁,h₂,h₃,mem_univ]

theorem same_readout (x y : X)
    (hx : x 1-r.D*x 0 = y 1-r.D*y 0) (hy : x 2 = y 2) (hz : x 3 = y 3) :
    readout (Rim.mesh r f c) current 0 x = readout (Rim.mesh r f c) current 0 y := by
  have hs : select (Rim.mesh r f c) x = select (Rim.mesh r f c) y := by
    simp only [Rim.mesh,Rim.stack,Rim.lower,Rail.top,select,Rim.level_eq,Rail.plane_level,
      Curved.shock_level,hx,hy,hz]
  rw [readout,readout,hs]
  exact every_select (stored_all f c r hy) y

def stored (r : Rig) (f : Profile) (c : Arc) (ws : List Wall) (t : ℝ) (u : Vec) :=
  (cell ws).indicator (readout (Rim.mesh r f c) current 0) (face (Control.plane 0 t) u)

theorem stored_pull (hs : Boost.SpatialWalls ws) (hw : Stationary ws) (t : ℝ) (u : Vec) :
    stored r f c (Boost.walls (travel r) ws) t u =
      stored r f c ws 0 (u - t • travel r) := by
  let x := face (Control.plane 0 t) u
  let y := face (Control.plane 0 0) (u - t • travel r)
  have hh (k : Axis) : Boost.pull (travel r) x k.succ = y k.succ := by
    rw [show x = face (Control.plane 0 t) u from rfl,Boost.pull_slice]
    simp only [y,face,Control.plane,Boost.ins_zero_succ]
  have he : x ∈ cell (Boost.walls (travel r) ws) ↔ y ∈ cell ws := by
    rw [Boost.cell_walls _ hs,mem_preimage]
    exact hw _ _ (hh 0) (hh 1) (hh 2)
  unfold stored
  by_cases h : x ∈ cell (Boost.walls (travel r) ws)
  · rw [indicator_of_mem h,indicator_of_mem (he.mp h)]
    obtain ⟨_,h₁,h₂,h₃⟩ := pull_lab r x
    apply same_readout
    · have ht : y 0 = 0 := ins_self 0 _ _
      exact (h₁.symm.trans (hh 0)).trans (by rw [ht,mul_zero,sub_zero]; rfl)
    · exact h₂.symm.trans (hh 1)
    exact h₃.symm.trans (hh 2)
  rw [indicator_of_not_mem h,indicator_of_not_mem (mt he.mpr h)]

theorem stored_slice (hs : Boost.SpatialWalls ws) (hw : Stationary ws) (ht : w.g = Control.plane 0 t) :
    slice (Rim.mesh r f c) current (Boost.walls (travel r) ws) w =
      ∫ y, stored r f c ws 0 y := by
  rw [Boost.slice_integral (spatial r f c) ht (Boost.spatial_walls _ hs)]
  change (∫ y, stored r f c (Boost.walls (travel r) ws) t y) = _
  simp only [stored_pull r f c hs hw]
  have hm := measurePreserving_sub_right volume (t • travel r)
  exact hm.integral_comp (hm.measurable.measurableEmbedding fun _ _ h => sub_left_inj.mp h) _

theorem constant (hs : Boost.SpatialWalls ws) (hw : Stationary ws) (T q : ℝ) :
    let m := Rail.Stability.arcBook r f c (Boost.walls (travel r) ws) 0 T q
    m.last = m.first := by
  dsimp only [Rail.Stability.arcBook,Control.ledger]
  rw [stored_slice r f c hs hw (show (upper 0 T).g = Control.plane 0 T from rfl),
    stored_slice r f c hs hw (show (lower 0 0).g = Control.plane 0 0 from rfl)]

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.lens_stationary
#print axioms Kasumi.Impact.Atlas.TrackingLens.box_stationary
#print axioms Kasumi.Impact.Atlas.TrackingLens.same_readout
#print axioms Kasumi.Impact.Atlas.TrackingLens.stored_pull
#print axioms Kasumi.Impact.Atlas.TrackingLens.stored_slice
#print axioms Kasumi.Impact.Atlas.TrackingLens.constant
