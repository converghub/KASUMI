import ImpactTrackingLensEntropyReport

/-! Application-level entropy identity and strictly positive stream contributions for either allowed reinforcement choice. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (Inputs Legal rig vessel vortex coefficient tracking read)
open Rail.Stability (heat cap Models)
open Reinforced (material experiment)

variable {z : Inputs} (h : Legal z) {q : ℝ}


theorem app_entropy (i : Bool) :
    let r := rig h
    EntropyReport r (vortex h) (vessel h.2.2.2) (material r (coefficient z))
      i z.length z.duration :=
  entropy_report (Rail.AppMaterial.packet _ _ _ _) rfl (length_pos h) (duration_pos h)
    (duration_le h) i

theorem app_entropy_sum :
    let r := rig h
    let c := vessel h.2.2.2
    let f := vortex h
    let S := material r (coefficient z)
    let L := (z.length:ℝ)
    let T := (z.duration:ℝ)
    (∑ i : Bool, netEntropy r f c S i L T) =
      entropyOut r f c true L T + entropyOut r f c false L T ∧
      ∀ i : Bool, 0 < netEntropy r f c S i L T := by
  intro r c f S L T
  refine ⟨?_,fun i => ?_⟩
  · rw [Fintype.sum_bool]
    exact congrArg₂ (· + ·) (app_entropy h true).value (app_entropy h false).value
  obtain ⟨h₁,h₂,h₃⟩ := (app_entropy h i).positive
  exact (app_entropy h i).balance.symm ▸ add_pos (add_pos h₁ h₂) h₃

theorem app_second_law :
    let r := rig h
    let c := vessel h.2.2.2
    let f := vortex h
    let S := material r (coefficient z)
    Rail.Window.Streams r f c S ∧ Rail.Window.Mixture r f c S := by
  intro r c f S
  have hp := Rail.AppMaterial.packet r (coefficient z) f c
  have he (i : Bool) : Rail.Window.flux r f c S i = Rim.entropyFlux r f c i :=
    Reinforced.readout_eq hp (fun _ _ => rfl)
  have hs := Rim.perfect_second_law r f c ((Rail.perfect_slip_iff r).mpr rfl)
  simp only [Rail.Window.Streams,Rail.Window.Mixture,he]
  exact ⟨hs,Rim.mixture_of_streams r f c hs⟩

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_entropy
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_entropy_sum
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_second_law
