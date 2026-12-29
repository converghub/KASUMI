import ImpactWindowMaterial

/-! The capillary surface stays attached to the coupled currents. The two entropy thresholds, volume production and interface production are evaluated on the substituted solution. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

open Control

def flux (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) (i : Bool) :=
  readout (experiment r f c S) (Rim.entropyCurrent r c i)

def Streams (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) :=
  ∀ i φ, Test φ → 0 ≤ φ → tsupport φ ⊆ Rim.domain r c →
    (∫ x, Wedge.work φ (flux r f c S i) x) ≤ 0

def Mixture (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) :=
  ∀ φ, Test φ → 0 ≤ φ → tsupport φ ⊆ Rim.domain r c →
    (∫ x, Wedge.work φ (flux r f c S false + flux r f c S true) x) ≤ 0

variable (h : MaterialConditions r k₀ S)
include h

theorem capillary (v : Models r) :
    Surface.Conserves (experiment r f c S) (Rim.membranes c) (Rim.domain r c) ∧
      OnEdges (Surface.Attached (curved r f c (Stability.heat v)) (Rim.membranes c))
        (experiment r f c S) (Rim.domain r c) := by
  have hp := packet f c h
  have hc := (Reinforced.conserves_iff hp).mpr (Rim.conserved r f c)
  have ht : Reinforced.KeepsTags S (Rim.membranes c) := fun _ _ _ => rfl
  refine ⟨hc,?_⟩
  have hw := (Reinforced.presents_iff hp ht).mpr (Rim.presents r f c (Rim.domain r c))
  exact (Surface.conservation_iff (Rim.open_domain r c) (smooth f c h)
    (coupled f c h v (Subset.refl _)) hw).mp hc

theorem flux_eq (i : Bool) : flux r f c S i = Rim.entropyFlux r f c i :=
  Reinforced.readout_eq (packet f c h) (fun _ _ => rfl)

theorem second_law : Streams r f c S ↔ criticalSlip r ≤ r.d.V := by
  simp only [Streams,flux_eq f c h]
  exact Rim.second_law_iff r f c

theorem mixture_law : Mixture r f c S ↔ Rim.mixtureCriticalSlip r ≤ r.d.V := by
  simp only [Mixture,flux_eq f c h]
  exact Rim.mixture_law_iff r f c

theorem mixture_of_streams (hs : Streams r f c S) : Mixture r f c S := by
  simp only [Streams,Mixture,flux_eq f c h] at *
  exact Rim.mixture_of_streams r f c hs

theorem entropy_identity (i : Bool) {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ Rim.domain r c) :
    let m := experiment r f c S
    (∫ x, Wedge.work φ (flux r f c S i) x) + (Flow.component m (Rim.volumeEntropy i) φ +
      surface m (jump (Rim.entropyCurrent r c i)) φ) = 0 := by
  dsimp only [Reinforced.experiment]
  rw [flux_eq f c h,
    Reinforced.components (V := Rim.volumeEntropy i) _ _ (fun _ => rfl),
    Reinforced.surfaces (F := jump (Rim.entropyCurrent r c i)) (packet f c h) (fun _ => rfl)]
  exact Rim.entropy_balance r f c i hp hs

theorem outflow (hs : Streams r f c S) (i : Bool) {a b : ℝ} {ws : List Wall}
    (s : Rim.Sample r c ws a b) :
    let m := experiment r f c S
    let A := slab a b ws
    let J := net m (Rim.entropyCurrent r c i) A (fun _ => 1)
    0 < J ∧ J = Flow.component m (Rim.volumeEntropy i) (Control.unit A) +
      surface m (jump (Rim.entropyCurrent r c i)) (Control.unit A) := by
  dsimp only [Reinforced.experiment]
  rw [Reinforced.net_eq (C := Rim.entropyCurrent r c i) (packet f c h) (fun _ _ => rfl),
    Reinforced.components (V := Rim.volumeEntropy i) _ _ (fun _ => rfl),
    Reinforced.surfaces (F := jump (Rim.entropyCurrent r c i)) (packet f c h) (fun _ => rfl)]
  exact ⟨Rim.entropy_sample f i ((second_law f c h).mp hs) s,
    Rim.entropy_net r f c i _ s.compact s.inside⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.capillary
#print axioms Kasumi.Impact.Atlas.Rail.Window.flux_eq
#print axioms Kasumi.Impact.Atlas.Rail.Window.second_law
#print axioms Kasumi.Impact.Atlas.Rail.Window.mixture_law
#print axioms Kasumi.Impact.Atlas.Rail.Window.mixture_of_streams
#print axioms Kasumi.Impact.Atlas.Rail.Window.entropy_identity
#print axioms Kasumi.Impact.Atlas.Rail.Window.outflow
