import ImpactTrackingLensConductive

/-! Physical fluxes on the bottom and top planes. At the lower face both possible cold traces have zero current. The only upper export is conduction in the solid. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Reinforced (Material experiment)
open Film (sign)
variable {r : Rig} {f : Profile} {c : Arc} {S : Material} {L T : ℝ}
variable (hp : Every (Reinforced.Fits S) (Rim.mesh r f c))


theorem transverse_choice (r : Rig) (f : Profile) (c : Arc) (g : Graph) (s : ℝ)
    (h : g.n ≠ 1) (y : Vec) :
    near g s (Rim.mesh (rest r) f c) y =
      near g s (Rim.stack (rest r) f c (downstream (face g y 1))) y := by
  rw [Rim.mesh,near,shock_look _ _ _ _ h,downstream]
  split <;> rfl

theorem bottom_trace (r : Rig) (f : Profile) (c : Arc) (L : ℝ) (y : Vec) :
    inwardCurrent current (Rim.mesh (rest r) f c) 2 (cuts c L 1 false) y = 0 := by
  let g := Control.plane 2 (-2-c.R)
  have hl : level (Rail.plane 0) (face g y) < 0 := by
    rw [Rail.plane_level,show face g y 2 = -2-c.R from ins_self _ _ _]
    linarith [c.radius]
  have hn : g.n ≠ 1 := (by decide : (2:Slot) ≠ 1)
  change current (near g 1 _ y) 2 (face g y) = _
  rw [transverse_choice _ _ _ _ _ hn,Rim.stack,near,look,if_neg hl.ne,if_pos hl.le,Rim.lower,near]
  split
  · exact (offset_beam _ _ _ _ _).2.2.1
  exact (beam _ _ _ _).2.2.1

theorem top_state (r : Rig) (f : Profile) (c : Arc) (y : Vec) :
    near (Control.plane 2 2) (-1) (Rim.mesh (rest r) f c) y =
      Rail.layers (rest r) true (downstream (y 1)) := by
  let g := Control.plane 2 2
  have hn : g.n ≠ 1 := (by decide : (2:Slot) ≠ 1)
  have hy : face g y 2 = 2 := ins_self _ _ _
  have h₀ : level (Rail.plane 0) (face g y) > 0 := by rw [Rail.plane_level,hy]; norm_num
  have h₁ : level (Rail.plane 1) (face g y) > 0 := by rw [Rail.plane_level,hy]; norm_num
  change near g (-1) _ y = _
  rw [transverse_choice _ _ _ _ _ hn,Rim.stack,near,look,if_neg h₀.ne',if_neg (not_le.mpr h₀),
    Rail.top,near,look,if_neg h₁.ne',if_neg (not_le.mpr h₁),near]
  rfl

theorem top_trace (r : Rig) (f : Profile) (c : Arc) (L : ℝ) (y : Vec) :
    inwardCurrent current (Rim.mesh (rest r) f c) 2 (cuts c L 1 true) y =
      Rail.density r (downstream (y 1)) * (topRate r true (y 0) + topRate r false (y 0)) := by
  let g := Control.plane 2 2
  have hy : face g y 2 = 2 := ins_self _ _ _
  change current (near g (-1) _ y) 2 (face g y) = _
  rw [top_state,(hot_beam _ _ _ _).2.2.1,top_export (rest r) true _ hy,top_export (rest r) false _ hy]
  rfl

def topFlow (r : Rig) (c : Arc) (L T : ℝ) :=
  L*c.R*(Rail.density r false + Rail.density r true)*(topCurrent r true T + topCurrent r false T)

include hp

theorem bottom_panel (L T : ℝ) : panel r f c S L T 1 false = 0 := by
  rw [flux_form hp]
  have he : inwardCurrent current (Rim.mesh (rest r) f c) (1:Axis).succ (cuts c L 1 false) = 0 :=
    funext (bottom_trace r f c L)
  rw [he]
  simp

theorem top_panel (hL : 0 < L) (hT : 0 < T) :
    panel r f c S L T 1 true = topFlow r c L T := by
  have he : viewport (cuts c L 1 true) T = column T L (Ioc (-(c.R/2)) (c.R/2)) :=
    Set.ext (y_visible c true L T)
  rw [flux_form hp,he,show (1:Axis).succ = 2 from rfl,flat_column hL T _ measurableSet_Ioc (Rail.density r)
    (fun t => topRate r true t + topRate r false t) (fun y _ => top_trace r f c L y),
    top_pair _ hT,Real.volume_real_Ioc,max_eq_left (by linarith [c.radius]),topFlow,
    show sign true = 1 from rfl]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.transverse_choice
#print axioms Kasumi.Impact.Atlas.TrackingLens.bottom_trace
#print axioms Kasumi.Impact.Atlas.TrackingLens.top_state
#print axioms Kasumi.Impact.Atlas.TrackingLens.top_trace
#print axioms Kasumi.Impact.Atlas.TrackingLens.bottom_panel
#print axioms Kasumi.Impact.Atlas.TrackingLens.top_panel
