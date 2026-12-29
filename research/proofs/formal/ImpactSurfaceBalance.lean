import ImpactSurfaceSheets

/-! Conservation as a single distribution with regular bulk currents and singular surface currents. The coupling hypothesis is the local traction and power, with no integrated cancellation assumed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

open Flow

variable {I β : Type} [Fintype I] [Fintype β]

def Attached (J : Loads I) (W : β → Layer (State I)) (e : Face I) :=
  (∀ i, combined J (.impulse i) e =
    ∑ b, packet (W b) (fun y => force (W b).energy y i) e) ∧
  combined J .energy e = ∑ b, packet (W b) (power (W b).energy) e

theorem divergence_continuous {C : Current3} (hc : ∀ i, ContDiff ℝ 1 (C i)) :
    Continuous (div C) :=
  continuous_finset_sum _ fun i _ =>
    ((hc i).continuous_fderiv le_rfl).clm_apply continuous_const

theorem force_continuous {S : Sheet} (E : Energy S) (i : Axis) :
    Continuous (fun y => force E y i) := by
  simp_rw [force_deriv]
  exact (divergence_continuous (momentum_regular E i)).neg

theorem power_continuous {S : Sheet} (E : Energy S) : Continuous (power E) := by
  have e : power E = fun y => -div (energyFlow E) y := funext (power_deriv E)
  rw [e]
  exact (divergence_continuous (stress_smooth E 0)).neg

variable {p : Mesh I} {J : Loads I} {A : Set X} {W : β → Layer (State I)}

theorem coupled (hc : SmoothFlux p) (h : CoupledLaw p J A)
    (hw : presents p W A) (ha : OnEdges (Attached J W) p A)
    {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ A) :
    (∫ x, Wedge.work φ (readout p (summed .mass)) x) = 0 ∧
    (∀ i, (∫ x, Wedge.work φ (readout p (summed (.impulse i))) x) +
      ∑ b, pairing (W b).sheet (momentumFlow (W b).energy i) φ = 0) ∧
    (∫ x, Wedge.work φ (readout p (summed .energy)) x) +
      ∑ b, pairing (W b).sheet (energyFlow (W b).energy) φ = 0 := by
  have hs' := (subset_tsupport φ).trans hs
  refine ⟨mass_sum hc h hp hs,fun i => ?_,?_⟩
  · have e := conservative_sum hc h (.impulse i) (.inr (.inl ⟨i,rfl⟩)) φ hp hs
    have z := superpose hw (fun b y => force (W b).energy y i)
      (fun b => force_continuous (W b).energy i) hp hs
    rw [agree_surface (edges_mono ha (fun _ he => he.1 i)) hs',z] at e
    simp_rw [force_work _ _ hp]
    exact e
  have e := conservative_sum hc h .energy (.inr (.inr rfl)) φ hp hs
  have z := superpose hw (fun b => power (W b).energy)
    (fun b => power_continuous (W b).energy) hp hs
  rw [agree_surface (edges_mono ha (fun _ he => he.2)) hs',z] at e
  simp_rw [power_work _ hp]
  exact e

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.divergence_continuous
#print axioms Kasumi.Impact.Atlas.Surface.force_continuous
#print axioms Kasumi.Impact.Atlas.Surface.power_continuous
#print axioms Kasumi.Impact.Atlas.Surface.coupled
