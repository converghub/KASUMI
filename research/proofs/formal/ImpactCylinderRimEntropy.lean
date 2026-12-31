import ImpactCylinderRimCurrent

/-! Each distributional entropy inequality and its collective variant have
the same sharp threshold in every inertial frame. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def dissipative (C : Current) (A : Set X) := ∀ φ, Test φ → 0 ≤ φ → tsupport φ ⊆ A →
  (∫ x, Wedge.work φ C x) ≤ 0

def eachLaw := ∀ n, dissipative (entropyFlux r f c v n) (strip r c v)
def combinedLaw := dissipative (mixtureFlux r f c v) (strip r c v)

theorem dissipative_frame (C : Current) (A : Set X) :
    dissipative (Boost.carry v C) (Boost.pull v ⁻¹' A) ↔ dissipative C A := by
  constructor
  · intro h φ hp hn hs
    rw [← integral_frame v]
    exact h _ (Boost.probe_test v hp) (fun x => hn (Boost.pull v x)) (by
      rw [Boost.probe_tsupport]
      exact preimage_mono hs)
  intro h ψ hp hn hs
  have ht : tsupport (ψ ∘ Boost.pull (-v)) ⊆ A := by
    have he := preimage_mono (f := Boost.pull (-v)) hs
    rw [Boost.preimage_cancel] at he
    rwa [Boost.probe_tsupport]
  rw [← Boost.probe_cancel v ψ,integral_frame]
  exact h _ (Boost.probe_test (-v) hp) (fun x => hn (Boost.pull (-v) x)) ht

theorem each_iff : eachLaw r f c v ↔ Rail.criticalSlip r ≤ r.d.V := by
  rw [← Rim.second_law_iff r f c,eachLaw,Rim.SecondLaw]
  apply forall_congr'
  intro n
  rw [entropy_flux_frame]
  exact dissipative_frame _ _ _

theorem combined_iff : combinedLaw r f c v ↔ Rim.mixtureCriticalSlip r ≤ r.d.V := by
  rw [← Rim.mixture_law_iff r f c,combinedLaw,mixture_flux_frame]
  exact dissipative_frame _ _ _

theorem volume_entropy_frame (x : X) (m : Flow.State Bool) :
    Rim.volumeEntropy i (Boost.state v m) x = Rim.volumeEntropy i m (Boost.pull v x) := by
  simp only [Rim.volumeEntropy,Rim.thermalSupply,Boost.heat_state]
  simp only [Boost.state,Boost.viscosity_body]
  simp only [Boost.body,Function.comp_apply,Boost.dx_space]

theorem flight_entropy_balance {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ strip r c v) :
    (∫ x, Wedge.work φ (entropyFlux r f c v i) x) +
      (Flow.component (flight r f c v) (Rim.volumeEntropy i) φ +
        surface (flight r f c v) (jump (heatCurrent r c v i)) φ) = 0 := by
  have ht : tsupport (φ ∘ Boost.pull (-v)) ⊆ Rim.domain r c := by
    rw [strip] at hs
    have he := preimage_mono (f := Boost.pull (-v)) hs
    rw [Boost.preimage_cancel] at he
    rwa [Boost.probe_tsupport]
  rw [← Boost.probe_cancel v φ,entropy_integral]
  rw [flight,Boost.surface_mesh _ (spatial r f c)
    (fun _ he => Boost.jump_edge v (heat_current_frame r c v i) he)]
  rw [Boost.component_mesh _ (spatial r f c) (volume_entropy_frame v i)]
  exact Rim.entropy_balance _ _ _ _ (Boost.probe_test _ hp) ht

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.dissipative_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.each_iff
#print axioms Kasumi.Impact.Atlas.Cylinder.combined_iff
#print axioms Kasumi.Impact.Atlas.Cylinder.volume_entropy_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.flight_entropy_balance
