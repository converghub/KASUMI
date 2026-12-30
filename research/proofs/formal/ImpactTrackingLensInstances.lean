import ImpactTrackingLensMaterial
import ImpactAppMaterialCertified
import ImpactAppMaterialLimited

/-! Regression tests on the two rational cases shipped by the evaluator. They have identical caloric observations for every lens, despite distinct transverse elastic stiffness. The shorter sufficient test remains unaltered. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)


open Rail.AppMaterial (Inputs Legal rig vessel vortex coefficient read)
open Rail.Stability (Models)
open Reinforced (material)

theorem certifiedCase : Legal Rail.AppMaterial.Casee8b0123910002729e93d.data :=
  Rail.AppMaterial.Casee8b0123910002729e93d.legal
theorem timeLimited : Legal Rail.AppMaterial.Case0a7e30ecef413586e8ef.data :=
  Rail.AppMaterial.Case0a7e30ecef413586e8ef.legal

theorem both_reports :
    Result certifiedCase (rate certifiedCase) ∧ Result timeLimited (rate timeLimited) ∧
    Rail.AppMaterial.Casee8b0123910002729e93d.output.within = true ∧
    Rail.AppMaterial.Case0a7e30ecef413586e8ef.output.within = false :=
  ⟨requested _,requested _,rfl,rfl⟩

def chosen {z : Inputs} (h : Legal z) := material (rig h) (coefficient z)

theorem identical_observations :
    let h := certifiedCase
    SameReadings (rig h) (vortex h) (vessel h.2.2.2) (chosen certifiedCase) (chosen timeLimited) :=
  all_weights _ _ _ _ _

theorem identical_signals (q : ℝ) (g : Lens) :
    read certifiedCase q = read timeLimited q ∧
    signal certifiedCase q g = signal timeLimited q g ∧
    ∀ w u, observeFront certifiedCase q w u = observeFront timeLimited q w u := by
  refine ⟨identical_observations.ledger _ _ _ _,identical_observations.lens _ _ _ _ _,?_⟩
  intro w u
  rw [app_phases,app_phases]
  rfl

theorem distinct_stiffness (v : Models (rig certifiedCase)) (j i : Bool)
    (x : X) (hy : x 2 < 2) :
    Rail.Window.rankTest (rig certifiedCase) (chosen certifiedCase) v j i x hy
      Reinforced.polarization Reinforced.direction 0 = 107/50 ∧
    Rail.Window.rankTest (rig timeLimited) (chosen timeLimited) v j i x hy
      Reinforced.polarization Reinforced.direction 0 = 1 := by
  refine ⟨(Rail.AppMaterial.selected certifiedCase v j i x hy).trans ?_,
    (Rail.AppMaterial.selected timeLimited v j i x hy).trans ?_⟩
  · rw [show Rail.AppMaterial.transverse Rail.AppMaterial.Casee8b0123910002729e93d.data =
      107/50 by decide +kernel]
    norm_num
  rw [show Rail.AppMaterial.transverse Rail.AppMaterial.Case0a7e30ecef413586e8ef.data =
      1 by decide +kernel]
  norm_num

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.certifiedCase
#print axioms Kasumi.Impact.Atlas.TrackingLens.timeLimited
#print axioms Kasumi.Impact.Atlas.TrackingLens.both_reports
#print axioms Kasumi.Impact.Atlas.TrackingLens.identical_observations
#print axioms Kasumi.Impact.Atlas.TrackingLens.identical_signals
#print axioms Kasumi.Impact.Atlas.TrackingLens.distinct_stiffness
