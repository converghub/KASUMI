import ImpactPopulationObserved

/-! Explicit intercept for a frozen design. Use only observed coverage, unmarked shock loads, state and mass samples, signed instrument readings and the energies at the inspected points. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

def zeroReadings (c : Index P → ℝ) :=
  predicted s - ∑ j, c j * predicted ((windows P).get j) +
    ∑ x ∈ sites P, ceiling E.S E.F x * (discrepancy P c ⬝ᵥ atom P s x)

/-- The decoder accepts scalars, with one point value for each distinct hidden probe. -/
def decode (c : Index P → ℝ) (values : Index P → ℝ) (points : Plane → ℝ) :=
  zeroReadings P s c + ∑ j, c j * values j -
    ∑ x ∈ sites P, points x * (discrepancy P c ⬝ᵥ atom P s x)

def instruments (G : Plane → ℝ) (i : Index P) := display ((windows P).get i) G

theorem zero_readings (c : Index P → ℝ) :
    zeroReadings P s c = display s (ceiling E.S E.F) - calibration P s c (ceiling E.S E.F) := by
  simp only [zeroReadings,predicted_eq,calibration,sub_sub_eq_add_sub]
  ring

theorem eq_decode (hg : observable E G) {c : Index P → ℝ}
    (hc : Observation.Balanced (panel P s) (discrepancy P c) (unresolved P)) :
    display s G = decode P s c (instruments P G) G := by
  have he := (calibration_formula P s (extended hg) hc).trans
    (calibration_formula P s (ceiling_ok E) hc).symm
  rw [decode,zero_readings,←he]
  unfold calibration instruments
  ring

theorem reference_free :
    (∀ G, observable E G → logbook P G = logbook P E.F → display s G = display s E.F) ↔
    ∃ c, ∀ G, observable E G → display s G = decode P s c (instruments P G) G := by
  rw [identifiable]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,fun _ hg => eq_decode P s hg hc⟩
  · rintro ⟨c,hc⟩
    apply (fixed_formula P s).mpr
    refine ⟨c,zeroReadings P s c,fun G hg => ?_⟩
    rw [hc G hg]
    simp only [calibration,decode,instruments,add_sub_assoc]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.zero_readings
#print axioms Kasumi.Impact.Atlas.Calorimetry.eq_decode
#print axioms Kasumi.Impact.Atlas.Calorimetry.reference_free
