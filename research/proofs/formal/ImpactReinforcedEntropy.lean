import ImpactReinforcedSample
import ImpactRimEntropy

/-! The energy of the cylindrical interface, the transported entropy
and its physical flux are read from the substituted mesh. The two
critical sliding speeds remain distinct when the materials differ. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)
open Crossing (Profile)

variable (r : Rig) (f : Profile) (c : Rim.Arc) (w : ℝ)

theorem rim_conserved :
    Surface.Conserves (rim r f c w) (Rim.membranes c) (Rim.domain r c) := by
  intro φ hp hs
  simp only [rim,summed (rim_fits r f c w)]
  exact Rim.conserved r f c φ hp hs

theorem rim_presents (A : Set X) :
    Surface.presents (rim r f c w) (Rim.membranes c) A := by
  intro i
  refine Eventually.of_forall fun x _ => ?_
  rw [rim,select_mesh]
  exact Rim.tag_mesh r f c x

theorem rim_attached : OnEdges (Surface.Attached (Rim.loads r f c) (Rim.membranes c))
    (rim r f c w) (Rim.domain r c) :=
  (Surface.conservation_iff (Rim.open_domain r c) (rim_smooth r f c w) (rim_law r f c w)
    (rim_presents r f c w _)).mp (rim_conserved r f c w)

def entropyFlux (i : Bool) := readout (rim r f c w) (Rim.entropyCurrent r c i)

theorem entropy_flux (i : Bool) : entropyFlux r f c w i = Rim.entropyFlux r f c i :=
  readout_eq (rim_fits r f c w) (fun _ _ => rfl)

theorem entropy_balance (i : Bool) {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ Rim.domain r c) :
    (∫ x, Wedge.work φ (entropyFlux r f c w i) x) +
      (Flow.component (rim r f c w) (Rim.volumeEntropy i) φ +
        surface (rim r f c w) (jump (Rim.entropyCurrent r c i)) φ) = 0 := by
  rw [entropy_flux,rim,components (V := Rim.volumeEntropy i) _ _ (fun _ => rfl),
    surfaces (F := jump (Rim.entropyCurrent r c i)) (rim_fits r f c w) (fun _ => rfl)]
  exact Rim.entropy_balance r f c i hp hs

def SecondLaw : Prop :=
  ∀ i φ, Test φ → 0 ≤ φ → tsupport φ ⊆ Rim.domain r c →
    (∫ x, Wedge.work φ (entropyFlux r f c w i) x) ≤ 0

def MixtureLaw : Prop :=
  ∀ φ, Test φ → 0 ≤ φ → tsupport φ ⊆ Rim.domain r c →
    (∫ x, Wedge.work φ (entropyFlux r f c w false + entropyFlux r f c w true) x) ≤ 0

theorem second_law_iff : SecondLaw r f c w ↔ Rail.criticalSlip r ≤ r.d.V := by
  simp only [SecondLaw,entropy_flux]
  exact Rim.second_law_iff r f c

theorem mixture_law_iff : MixtureLaw r f c w ↔ Rim.mixtureCriticalSlip r ≤ r.d.V := by
  simp only [MixtureLaw,entropy_flux]
  exact Rim.mixture_law_iff r f c

open Control

theorem entropy_window (hc : Rail.criticalSlip r ≤ r.d.V) (i : Bool) :
    0 < net (rim r f c w) (Rim.entropyCurrent r c i)
      (slab 0 (window r) (Rim.chamber r c (window r))) (fun _ => 1) := by
  rw [rim,net_eq (C := Rim.entropyCurrent r c i) (rim_fits r f c w) (fun _ _ => rfl)]
  exact Rim.entropy_sample f i hc rim_window

theorem detects (hc : Rail.criticalSlip r ≤ r.d.V) :
    let p := rim r f c w
    let J := Rim.loads r f c
    let T := window r
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ tsupport φ ⊆ Rim.span r c T ∧
      φ (Rim.crossing r c (T/2) 0) = 1 ∧ φ (Rail.junction r (T/2) 0) = 1 ∧
      0 < Surface.pairing (Rim.sheet c) (Surface.momentumFlow (Rim.energy c) 1) φ ∧
      Flow.observed p φ - Flow.work p J φ = ∑ l, Flow.heats p J φ l ∧
      (∀ l, 0 < Flow.heats p J φ l) ∧
      (∀ i, (∫ x, Wedge.work φ (entropyFlux r f c w i) x) < 0) ∧
      (∫ x, Wedge.work φ (entropyFlux r f c w false + entropyFlux r f c w true) x) < 0 := by
  have hp := rim_fits r f c w
  have hj := rim_loads r f c (material r w)
  simp only [rim,observed hp,work hp hj,heats hp hj,entropy_flux]
  exact Rim.entropy_detects r f c hc (window_pos r) le_rfl

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_conserved
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_presents
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_attached
#print axioms Kasumi.Impact.Atlas.Reinforced.entropy_flux
#print axioms Kasumi.Impact.Atlas.Reinforced.entropy_balance
#print axioms Kasumi.Impact.Atlas.Reinforced.second_law_iff
#print axioms Kasumi.Impact.Atlas.Reinforced.mixture_law_iff
#print axioms Kasumi.Impact.Atlas.Reinforced.entropy_window
#print axioms Kasumi.Impact.Atlas.Reinforced.detects
