import ImpactDiffuseFrontShearMotion

/-!
The same globally invertible trajectory yields the Eulerian velocity and every component of F
at all material locations off the shock. Every material label crosses the plane once. On the
crossing itself we use the two chart traces.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (Y : X)

def branchAt : Bool := if label D Y ≤ 0 then false else true

theorem track_formula : track D P Y = chart D P (branchAt D Y) Y := by
  by_cases h : label D Y ≤ 0 <;> simp [track,chart,compress,branchAt,stretchX,h]

theorem relative_track :
    level (Curved.shock D.speed) (track D P Y) = compress D (label D Y) :=
  add_sub_cancel_left _ _

theorem on_track : OnPlane D (track D P Y) ↔ label D Y = 0 := by
  have h : compress D 0 = 0 := by simp [compress]
  change D.speed*Y 0 + compress D (label D Y) = D.speed*Y 0 ↔ _
  rw [add_eq_left,←h,(order_preserved D).injective.eq_iff,h]

theorem selection :
    (select (mesh D P) (track D P Y)).phase () = body D P (branchAt D Y) := by
  rw [selected,halves,select,relative_track]
  have h : compress D 0 = 0 := by simp [compress]
  have he : compress D (label D Y) ≤ 0 ↔ label D Y ≤ 0 := by
    exact (iff_of_eq (congrArg (compress D (label D Y) ≤ ·) h.symm)).trans
      (order_preserved D).le_iff_le
  by_cases hb : label D Y ≤ 0 <;> simp [branchAt,he,hb,select]

theorem local_chart (k : Slot) (h : label D Y ≠ 0) :
    (fun s => track D P (ray k Y s)) =ᶠ[𝓝 (0:ℝ)]
      (fun s => chart D P (branchAt D Y) (ray k Y s)) := by
  have ht : Tendsto (fun s => label D (ray k Y s)) (𝓝 (0:ℝ)) (𝓝 (label D Y)) := by
    have he := ((label_continuous D).comp
      (show Continuous (ray k Y) from continuous_const.add (continuous_id.smul continuous_const)))
    simpa [ContinuousAt,Function.comp_def,ray_zero] using he.continuousAt (x:=(0:ℝ))
  rcases lt_or_gt_of_ne h with hl|hr
  · filter_upwards [ht.eventually (eventually_lt_nhds hl)] with s hs
    rw [track_formula,branchAt,branchAt,if_pos hs.le,if_pos hl.le]
  filter_upwards [ht.eventually (eventually_gt_nhds hr)] with s hs
  rw [track_formula,branchAt,branchAt,if_neg (not_le.mpr hs),if_neg (not_le.mpr hr)]

theorem realization_velocity (h : label D Y ≠ 0) (i : Axis) :
    HasDerivAt (fun s => motionMap D P (ray 0 Y s) i.succ)
      (((select (mesh D P) (track D P Y)).phase ()).v (track D P Y) i) 0 := by
  rw [selection,track_formula D P Y]
  apply (chart_velocity D P (branchAt D Y) Y i).congr_of_eventuallyEq
  exact (local_chart D P Y 0 h).mono fun s hs => congrFun hs i.succ

theorem realization_gradient (h : label D Y ≠ 0) (i a : Axis) :
    HasDerivAt (fun s => motionMap D P (ray a.succ Y s) i.succ)
      (((select (mesh D P) (track D P Y)).phase ()).F (track D P Y) i a) 0 := by
  rw [selection,track_formula D P Y]
  apply (chart_gradient D P (branchAt D Y) Y i a).congr_of_eventuallyEq
  exact (local_chart D P Y a.succ h).mono fun s hs => congrFun hs i.succ

def crossing (a : ℝ) := -a/D.m

theorem crossing_sign :
    label D Y = D.m*(Y 0-crossing D (Y 1)) := by
  rw [label,crossing,mul_sub,mul_div_cancel₀ _ D.m_pos.ne']
  ring

theorem crossing_once : OnPlane D (motionMap D P Y) ↔ Y 0 = crossing D (Y 1) := by
  change OnPlane D (track D P Y) ↔ _
  rw [on_track,crossing_sign,mul_eq_zero,sub_eq_zero,or_iff_right D.m_pos.ne']

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.track_formula
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.relative_track
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.on_track
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.selection
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.local_chart
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.realization_velocity
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.realization_gradient
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.crossing_sign
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.crossing_once
