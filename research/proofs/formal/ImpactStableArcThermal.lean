import ImpactStableArcEqual

/-! The entropy used in the second law is the actual caloric coordinate in every reconstructed state. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

variable {φ : Scalar}

variable (c : Rim.Arc)
open Control

variable (i : Bool) (m : Flow.State Bool) (x : X)

def actualLaw (hh : 0 < Rim.thermalLabel i m x) : Interface.Caloric :=
  if (m.phase i).solid then lawFor v hh else thermalEOS (Rim.entropyEOS r c m) hh

def LocalAgreement : Prop :=
  ∀ hh : 0 < Rim.thermalLabel i m x,
    Interface.Germ.Agrees (thermalEOS (Rim.entropyEOS r c m) hh)
      (actualLaw v c i m x hh) ((m.phase i).ρ x)⁻¹ (Rim.specificEntropy r c i m x)

theorem fluid_local (hs : (m.phase i).solid = false) : LocalAgreement v c i m x := by
  intro hh
  rw [actualLaw,hs,if_neg Bool.false_ne_true]
  exact EventuallyEq.rfl

theorem phase_local (j : Bool) : LocalAgreement v c i (layers r true j) x := by
  intro hh
  rw [actualLaw,if_pos (show ((layers r true j).phase i).solid = true from rfl),Rim.layer_entropy]
  obtain ⟨hg,hl⟩ := Rim.layer_data r c true i j x
  rw [hg]
  revert hh
  rw [hl]
  exact fun he => at_phase v j he

theorem every_local :
    Every (fun a => LocalAgreement v c i a x) (Rim.mesh r f c) := by
  apply Rim.extend
  · apply regions
    · exact fun _ => fluid_local v c i _ x rfl
    intro b j
    cases b
    · exact fluid_local v c i _ x rfl
    exact phase_local v c i x j
  exact fun _ => fluid_local v c i _ x rfl

def Verified : Prop :=
  let B := m.phase i
  let s := Rim.specificEntropy r c i m x
  ∃ hh : 0 < Rim.thermalLabel i m x,
    let E := actualLaw v c i m x hh
    0 < B.θ x ∧ 0 < B.ρ x ∧ B.e x = E.U (B.ρ x)⁻¹ s ∧
      HasDerivAt (E.U (B.ρ x)⁻¹) (B.θ x) s ∧
      HasDerivAt (fun u => E.U u s) (-B.p x) (B.ρ x)⁻¹

theorem transfer (hs : Rim.EntropyState r c i m x) (he : LocalAgreement v c i m x) :
    Verified v c i m x := by
  have hh := he hs.1
  obtain ⟨_,ht,hr,hu,hθ,hp⟩ := Rim.entropy_caloric r c i m x hs
  exact ⟨hs.1,ht,hr,hu.trans (Interface.Germ.agrees_value hh).symm,
    hθ.congr_of_eventuallyEq (Interface.Germ.entropy_slice hh),
    hp.congr_of_eventuallyEq (Interface.Germ.volume_slice hh)⟩

theorem caloric (hy : x 2 < 2) :
    Verified v c i (select (Rim.mesh r f c) x) x :=
  transfer v c i _ x (every_select (Rim.entropy_states r f c i x hy) x)
    (every_select (every_local v f c i x) x)

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.fluid_local
#print axioms Kasumi.Impact.Atlas.Rail.Stability.phase_local
#print axioms Kasumi.Impact.Atlas.Rail.Stability.every_local
#print axioms Kasumi.Impact.Atlas.Rail.Stability.transfer
#print axioms Kasumi.Impact.Atlas.Rail.Stability.caloric
