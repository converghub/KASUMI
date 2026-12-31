import ImpactTrackingLensSlipEntropy

/-! The entropy constitutive label and current under the boost of the moving chamber. Translation along the axis preserves temperature and the transverse coordinate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (tracking)
open Film (sign)
variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) {T L : ℝ}


theorem entropy_label_pull (m : Flow.State Bool) (x : X) :
    Rim.specificEntropy r c i (Boost.state (travel r) m) x =
      Rim.specificEntropy r c i m (Boost.pull (travel r) x) := by
  have hz : Boost.pull (travel r) 0 = 0 := by
    funext k
    simp [Boost.pull]
  have hy : Boost.pull (travel r) x 2 = x 2 := (pull_lab r x).2.2.1
  simp only [Rim.specificEntropy,Rim.entropyEOS,Rim.thermalLabel,Rim.tag,
    specific,Rail.factor,Boost.state,Boost.body,Function.comp_apply,hz,hy]

theorem entropy_boost (m : Flow.State Bool) :
    Rim.entropyCurrent r c i (Boost.state (travel r) m) =
      Boost.carry (travel r) (Rim.entropyCurrent r c i m) := by
  have hb : (Boost.state (travel r) m).phase i = Boost.body (travel r) (m.phase i) := rfl
  funext k x
  cases k using Fin.cases with
  | zero =>
    simp only [Boost.carry_time,Rim.entropyCurrent,hb,Fin.cases_zero,zero_div,add_zero,
      Boost.mass_body,Function.comp_apply,entropy_label_pull]
  | succ j =>
    have hq : (Boost.body (travel r) (m.phase i)).q x j =
        (m.phase i).q (Boost.pull (travel r) x) j := rfl
    have ht : (Boost.body (travel r) (m.phase i)).θ x =
        (m.phase i).θ (Boost.pull (travel r) x) := rfl
    simp only [Boost.carry_space,Rim.entropyCurrent,hb,Fin.cases_zero,Fin.cases_succ,zero_div,add_zero,
      Boost.mass_body,hq,ht,entropy_label_pull]
    ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_label_pull
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_boost
