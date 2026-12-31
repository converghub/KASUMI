import ImpactSurfaceBalance

/-! The measured bulk-plus-sheet distribution forces each exposed traction and power. Observing only the total does not identify individual layers. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

open Flow
variable {I β : Type} [Fintype I] [Fintype β] {p : Mesh I} {J : Loads I}
  {A : Set X} {W : β → Layer (State I)}

def Conserves (p : Mesh I) (W : β → Layer (State I)) (A : Set X) :=
  ∀ φ, Test φ → tsupport φ ⊆ A →
    (∫ x, Wedge.work φ (readout p (summed .mass)) x) = 0 ∧
    (∀ i, (∫ x, Wedge.work φ (readout p (summed (.impulse i))) x) +
      ∑ b, pairing (W b).sheet (momentumFlow (W b).energy i) φ = 0) ∧
    (∫ x, Wedge.work φ (readout p (summed .energy)) x) +
      ∑ b, pairing (W b).sheet (energyFlow (W b).energy) φ = 0

theorem recover_jump (ho : IsOpen A) (hc : SmoothFlux p) (h : CoupledLaw p J A)
    (hw : presents p W A) (q : Qty) (f : β → Function3) (hf : ∀ b, Continuous (f b))
    (hs : ∀ φ, Test φ → tsupport φ ⊆ A →
      (∫ x, Wedge.work φ (readout p (summed q)) x) +
        ∑ b, area (graph (W b).sheet) (f b) φ = 0) :
    OnEdges (fun e => combined J q e = ∑ b, packet (W b) (f b) e) p A := by
  have hz : Every (fun _ => Nice (0:Scalar)) p :=
    every_mono (summed_smooth hc q) (fun _ _ => nice continuous_const)
  have he (b : β) : RegularFaces (packet (W b) (f b)) p :=
    encoded_regular _ _ (hf b) p
  have hw' : WeakOn A (readout p (summed q))
      (surface p (fun e => ∑ b, packet (W b) (f b) e)) := by
    intro φ hp hk
    rw [superpose hw f hf hp hk]
    exact hs φ hp hk
  have hj := ((weak_iff ho (summed_smooth hc q) (V := 0) hz
    (regular_sum Finset.univ he)).mp hw').2
  exact edges_mono (edges_and hj h.2) fun _ e => (combined_jump _ e.2).symm.trans e.1

theorem conservation_iff (ho : IsOpen A) (hc : SmoothFlux p) (h : CoupledLaw p J A)
    (hw : presents p W A) :
    Conserves p W A ↔ OnEdges (Attached J W) p A := by
  refine ⟨fun he => ?_,fun ha _ hp hs => coupled hc h hw ha hp hs⟩
  apply edges_and
  · apply edges_all
    intro i
    apply recover_jump ho hc h hw (.impulse i) (fun b y => force (W b).energy y i)
      (fun _ => force_continuous _ _)
    intro φ hp hs
    simpa only [force_work _ _ hp] using (he φ hp hs).2.1 i
  apply recover_jump ho hc h hw .energy (fun b => power (W b).energy)
    (fun _ => power_continuous _)
  intro φ hp hs
  simpa only [power_work _ hp] using (he φ hp hs).2.2

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.recover_jump
#print axioms Kasumi.Impact.Atlas.Surface.conservation_iff
