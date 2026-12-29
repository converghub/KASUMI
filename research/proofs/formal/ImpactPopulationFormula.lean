import ImpactPopulationAtoms

/-! A global affine identity on all compatible laws, with coefficients of inspected state values given by the remaining atomic masses. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

def discrepancy (c : Index P → ℝ) := residual (contrast P none) (matrix P) c

def calibration (c : Index P → ℝ) (G : Plane → ℝ) :=
  (∑ j, c j * display ((windows P).get j) G) -
    ∑ x ∈ sites P, G x * (discrepancy P c ⬝ᵥ atom P s x)

theorem identity (hg : extension_ok E G) {c : Index P → ℝ}
    (hc : Observation.Balanced (panel P s) (discrepancy P c) (unresolved P)) :
    discrepancy P c ⬝ᵥ Observation.change (panel P s) positive (G-E.F) =
      ∑ x ∈ sites P, (G x-E.F x) * (discrepancy P c ⬝ᵥ atom P s x) := by
  have hi (i : Column P) : IntegrableOn (G-E.F) positive (panel P s i) := hg.2 _
  have hU : Observation.change (panel P s) positive (G-E.F) =
      Observation.change (panel P s) (unseenStates E) (G-E.F) :=
    unmeasured P s hg
  have hz : discrepancy P c ⬝ᵥ Observation.change (panel P s) (unresolved P) (G-E.F) = 0 := by
    rw [Observation.change,dotProduct,dot_moment _ _ (fun i => (hi i).mono_set
      (s := unresolved P) fun _ h => h.1),restriction,restriction]
    unfold Observation.Balanced at hc
    rw [hc,sub_self]
  rw [hU,integrate_sites P s hi,dotProduct_add,hz,zero_add]
  change row _ (∑ x ∈ sites P, (G-E.F) x • atom P s x) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => map_smul _ _ _

theorem calibration_formula (hg : extension_ok E G) {c : Index P → ℝ}
    (hc : Observation.Balanced (panel P s) (discrepancy P c) (unresolved P)) :
    display s G - calibration P s c G = display s E.F - calibration P s c E.F := by
  have he := identity P s hg hc
  rw [discrepancy,residual_eval] at he
  have hr := comparison P s hg
  have hh (j : Index P) := (hr (some j)).symm
  change ∀ j, matrix P j ⬝ᵥ Observation.change (panel P s) positive (G-E.F) =
    display ((windows P).get j) E.F - display ((windows P).get j) G at hh
  have hn : contrast P none ⬝ᵥ Observation.change (panel P s) positive (G-E.F) =
    display s E.F - display s G := (hr none).symm
  simp only [hn,hh,mul_sub,sub_mul,Finset.sum_sub_distrib] at he
  unfold calibration discrepancy
  linarith only [he]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.identity
#print axioms Kasumi.Impact.Atlas.Calorimetry.calibration_formula
