import ImpactTrackingLensColumn
import ImpactCylinderRimExchange

/-! The net momentum of both streams on a full symmetric arc. The observed two-sided width is 2L and the projected height is the radius. The interfacial energy flux vanishes. -/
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


open Rail.AppMaterial (tracking)
open Surface (force power)

theorem arc_mask (r : Rig) (c : Arc) (T L : ℝ) (y : Vec) :
    face (Rim.graph c) y ∈ cell (slab 0 T (tracking r c L)) ↔
      y 2 ∈ Ioo (-(c.R/2)) (c.R/2) ∧
      y 0 ∈ Ioo 0 T ∧ y 1 - r.D*y 0 ∈ Ioo (-L) L := by
  have h₀ : face (Rim.graph c) y 0 = y 0 := ins_other 2 _ y 0
  have h₁ : face (Rim.graph c) y 1 = y 1 := ins_other 2 _ y 1
  rw [Rail.AppMaterial.geometry,h₀,h₁,Rim.face_y,Rim.face_z,abs_lt,abs_lt]
  constructor
  · rintro ⟨a,b,h,_,_,k⟩
    exact ⟨k,⟨a,b⟩,h⟩
  rintro ⟨hz,⟨ht,ht'⟩,hx⟩
  exact ⟨ht,ht',hx,Rail.ArcProfile.lower_lt c.radius (y 2) ⟨hz.1,hz.2.le⟩,
    by linarith [height_lt c.R c.radius (y 2)],hz⟩

theorem projected_force (r : Rig) (c : Arc) (v : Vec) (hL : 0 < L) (hT : 0 < T) :
    area (Rim.graph c) (fun y => dot (force (Rim.energy c) y) v)
      (Control.unit (slab 0 T (tracking r c L))) = 2*L*c.R*T*Rim.gap c*v 1 := by
  let G := fun z : Fin 2 → ℝ =>
    (Ioo 0 T).indicator (fun _ => (1:ℝ)) (z 0) * (Ioo (-L) L).indicator (fun _ => (1:ℝ)) (z 1)
  let H := fun z : Vec => (Ioo (-(c.R/2)) (c.R/2)).indicator
    (powerDensity c v) (z 2) * G (Cylinder.base z)
  have he (y : Vec) : dot (force (Rim.energy c) y) v *
      Control.unit (slab 0 T (tracking r c L)) (face (Rim.graph c) y) =
        H (Boost.chart (travel r) 2 y) := by
    classical
    rw [Control.unit,indicator_apply,arc_mask,seam_chart]
    simp only [H,G,Cylinder.base,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,indicator_apply]
    by_cases hz : y 2 ∈ Ioo (-(c.R/2)) (c.R/2)
    · rw [force_profile _ _ _ (abs_lt.mpr hz)]
      simp only [hz,true_and,if_true]
      split_ifs <;> first | tauto | simp
    simp [hz]
  rw [area,show (fun y => dot (force (Rim.energy c) y) v *
    Control.unit (slab 0 T (tracking r c L)) (face (Rim.graph c) y)) = _ from funext he,
    Boost.chart_integral]
  unfold H
  rw [Cylinder.separate _ G]
  unfold G
  rw [coordinates,open_length _ _ hT,open_length _ _ (by linarith : -L < L),
    integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (span_band c).ordered.le,power_primitive v (span_band c)]
  simp only [heightWork,root,neg_sq]
  ring

theorem same_summed {S : Material} (m : Flow.State Bool) (hm : Reinforced.Fits S m)
    (q : Flow.Qty) : Flow.summed q (Reinforced.state S m) = Flow.summed q m := by
  funext k x
  simp only [Flow.summed,Reinforced.flux_eq hm]

include hp in
theorem mechanical_net (hL : 0 < L) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    let p := experiment r f c S
    let A := slab 0 T (tracking r c L)
    net p (Flow.summed .mass) A (fun _ => 1) = 0 ∧
    (∀ k, net p (Flow.summed (.impulse k)) A (fun _ => 1) =
      if k = 1 then 4*L*c.R*T*Rim.gap c else 0) ∧
    net p (Flow.summed .energy) A (fun _ => 1) = 0 := by
  have hs : Rim.Sample r c (tracking r c L) 0 T := Rail.AppMaterial.moving hL hT ht
  obtain ⟨hm,hp',he⟩ := surface_cell (Rim.smooth r f c) (Rim.conserved r f c) hs.compact hs.inside
  have hx (q : Flow.Qty) (ws : List Wall) := Reinforced.net_eq hp
    (fun m hm => same_summed m hm q) ws
  simp only [experiment,hx]
  refine ⟨hm,fun k => ?_,?_⟩
  · rw [hp']
    have h := projected_force r c (Surface.step k) hL hT
    have hd (u : Vec) : dot u (Surface.step k) = u k := by
      simp [dot,Surface.step,Pi.single_apply]
    simp only [hd] at h
    simp only [Fintype.sum_bool,Rim.membranes]
    change area (Rim.graph c) _ _ + area (Rim.graph c) _ _ = _
    rw [h]
    simp only [Surface.step,Pi.single_apply]
    split_ifs <;> first | tauto | ring
  rw [he]
  simp [Rim.membranes,Rim.energy,Rim.sheet,area,power_zero]

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.arc_mask
#print axioms Kasumi.Impact.Atlas.TrackingLens.projected_force
#print axioms Kasumi.Impact.Atlas.TrackingLens.same_summed
#print axioms Kasumi.Impact.Atlas.TrackingLens.mechanical_net
