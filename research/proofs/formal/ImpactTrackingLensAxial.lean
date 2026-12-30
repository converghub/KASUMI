import ImpactTrackingLensThrough

/-! Analytic axial flux on each actual moving wall. Only the constant pressure shift multiplies the lower phase integral. -/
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


theorem wall_position (c : Arc) (L : ℝ) (k : Axis) (j : Bool) :
    let w := (cuts c L k j).wall
    (∃ b, w.g = Control.plane k.succ b) ∧ -w.s = sign j := by
  fin_cases k <;> cases j <;> exact ⟨⟨_,rfl⟩,by simp [sign,cuts,lower,upper]⟩

include hp in
theorem flux_form (L T : ℝ) (k : Axis) (j : Bool) :
    panel r f c S L T k j =
      sign j * ∫ y, (viewport (cuts c L k j) T).indicator
        (inwardCurrent current (Rim.mesh (rest r) f c) k.succ (cuts c L k j)) y := by
  obtain ⟨⟨b,hb⟩,hs⟩ := wall_position c L k j
  rw [panel_rest _ _ _ j hp,trace_form current _ _ _ hb,hs]

def axialFlow (r : Rig) (f : Profile) (c : Arc) (T : ℝ) (j : Bool) :=
  2*T*(gasSpeed r j * (airEnergy r j * weighted f c + Rim.gap c * lowerWeighted f c) +
    2*c.R * layerSpeed r j * layerEnergy r j)

theorem axial_integral (r : Rig) (f : Profile) (c : Arc) (j : Bool) (T : ℝ) :
    T * (∫ p in transverse c, fluxStack r f c j p ∂(volume.prod volume)) =
      axialFlow r f c T j := by
  rw [← window_integral,fluxStack,(pieces c
    (continuous_const.mul f.smooth.continuous) (continuous_const.mul f.smooth.continuous)
    continuousOn_const continuousOn_const).2,const_weight,weights,axialFlow]
  ring

include hp in
theorem x_panel (hL : 0 < L) (hT : 0 < T) (j : Bool) :
    panel r f c S L T 0 j = sign j * axialFlow r f c T j := by
  classical
  have he (y : Vec) : (viewport (cuts c L 0 j) T).indicator
      (inwardCurrent current (Rim.mesh (rest r) f c) 1 (cuts c L 0 j)) y =
      (Ioo 0 T).indicator (fun _ => (1:ℝ)) (y 0) *
        (transverse c).indicator (fluxStack r f c j) (y 2,y 1) := by
    rw [indicator_apply,x_visible _ _ hL,x_trace _ _ _ _ hL,indicator_apply,indicator_apply]
    split_ifs <;> first | tauto | simp
  rw [flux_form hp]
  change sign j * (∫ y, (viewport (cuts c L 0 j) T).indicator
    (inwardCurrent current (Rim.mesh (rest r) f c) 1 (cuts c L 0 j)) y) = _
  simp_rw [he]
  rw [split_first,open_length _ _ hT,sub_zero,
    integral_indicator (show MeasurableSet (transverse c) from measurableSet_Ioc.prod measurableSet_Ioc),
    axial_integral]

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.wall_position
#print axioms Kasumi.Impact.Atlas.TrackingLens.flux_form
#print axioms Kasumi.Impact.Atlas.TrackingLens.axial_integral
#print axioms Kasumi.Impact.Atlas.TrackingLens.x_panel
