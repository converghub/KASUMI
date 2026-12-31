import ImpactTrackingLensPhaseWeights
import ImpactTrackingLensResult

/-! Any two permitted changes of stored elastic energy preserving the traced values and first derivatives have identical observation data. This does not assert equality of second variations. -/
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


open Rail.Stability (curved)
open Rail.AppMaterial (tracking)

structure SameReadings (r : Rig) (f : Profile) (c : Arc) (S U : Material) : Prop where
  ledger : ∀ ws a b q, Rail.Window.report r f c S ws a b q = Rail.Window.report r f c U ws a b q
  lens : ∀ g T a b q, reading r f c S g T a b q = reading r f c U g T a b q
  walls : ∀ L T k j, panel r f c S L T k j = panel r f c U L T k j
  localRate : ∀ q w u, pairedRate r f c S q w u = pairedRate r f c U q w u
  stream : ∀ i L T, netEntropy r f c S i L T = netEntropy r f c U i L T
  measure : ∀ i, Flow.component (experiment r f c S) (Rim.volumeEntropy i) =
    Flow.component (experiment r f c U) (Rim.volumeEntropy i)
  surface : ∀ i, Atlas.surface (experiment r f c S) (jump (Rim.entropyCurrent r c i)) =
    Atlas.surface (experiment r f c U) (jump (Rim.entropyCurrent r c i))
  conduction : ∀ i L T, entropyPanel r f c S i L T = entropyPanel r f c U i L T

include hp

theorem frame_independent (g : Lens) (T a b q : ℝ) :
    let J := curved r f c q
    reading r f c S g T a b q =
    net (Rim.mesh r f c) current (slab 0 T (moving r c g a b)) (fun _ => 1) -
      Flow.work (Rim.mesh r f c) J (mask r c g T a b) := by
  rw [reading,experiment,Reinforced.net_eq (C := current) hp (fun _ _ => rfl),
    Reinforced.work hp (Rail.Window.preserves f c r S _)]

theorem same_readings {U : Material} (hu : Every (Reinforced.Fits U) (Rim.mesh r f c)) :
    SameReadings r f c S U := by
  constructor
  · intro ws a b q
    exact (Reinforced.ledger_eq hp (Rail.Window.preserves f c r S q) ws a b).trans
      (Reinforced.ledger_eq hu (Rail.Window.preserves f c r U q) ws a b).symm
  · intro g T a b q
    rw [frame_independent hp,frame_independent hu]
  · intro L T k j
    rw [panel_rest _ _ _ _ hp,panel_rest _ _ _ _ hu]
  · intro q w u
    funext y
    rw [paired_rate,paired_rate]
  · intro i L T
    rw [netEntropy,netEntropy,experiment,experiment,
      Reinforced.net_eq (C := Rim.entropyCurrent r c i) hp (fun _ _ => rfl),
      Reinforced.net_eq (C := Rim.entropyCurrent r c i) hu (fun _ _ => rfl)]
  · intro i
    simp only [experiment,Reinforced.components (V := Rim.volumeEntropy i) S _ (fun _ => rfl),
      Reinforced.components (V := Rim.volumeEntropy i) U _ (fun _ => rfl)]
  · intro i
    simp only [experiment,
      Reinforced.surfaces (F := jump (Rim.entropyCurrent r c i)) (F' := jump (Rim.entropyCurrent r c i)) hp (fun _ => rfl),
      Reinforced.surfaces (F := jump (Rim.entropyCurrent r c i)) (F' := jump (Rim.entropyCurrent r c i)) hu (fun _ => rfl)]
  intro i L T
  obtain ⟨hw,ha,hb⟩ := cut_spatial c true L 1
  rw [entropyPanel,entropyPanel,transported r f c hp _ (fun _ _ => rfl) (entropy_boost r c i) T _ hw ha hb,
    transported r f c hu _ (fun _ _ => rfl) (entropy_boost r c i) T _ hw ha hb]

omit hp in
theorem all_weights (r : Rig) (f : Profile) (c : Arc) (a b : ℝ) :
    SameReadings r f c (Reinforced.material r a) (Reinforced.material r b) :=
  same_readings (Rail.AppMaterial.packet r a f c) (Rail.AppMaterial.packet r b f c)

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.frame_independent
#print axioms Kasumi.Impact.Atlas.TrackingLens.same_readings
#print axioms Kasumi.Impact.Atlas.TrackingLens.all_weights
