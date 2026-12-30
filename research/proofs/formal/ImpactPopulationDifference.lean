import ImpactPopulationMatrix

/-! Extended readings for a mathematical calibration function. It need only agree with the observed values on the relatively closed set. It need not be a constitutive law. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

def extension_ok (E : Experiment I) (G : Plane → ℝ) :=
  EqOn G E.F (positive ∩ closure E.S) ∧ ∀ s : Sensor E, IntegrableOn (G-E.F) positive (recorded E s.φ)

theorem extended (hg : observable E G) : extension_ok E G :=
  ⟨fun _ hx => close_gap E.energy hg.1 hx.1 hx.2,hg.2⟩

variable (P : Protocol E) (s : Gauge E)

theorem unmeasured (hg : extension_ok E G) :
    Observation.change (panel P s) positive (G-E.F) =
    Observation.change (panel P s) (Observation.hidden positive E.S) (G-E.F) := by
  have e : positive.indicator (G-E.F) =
      (Observation.hidden positive E.S).indicator (G-E.F) := by
    ext x
    by_cases hx : x ∈ positive
    · by_cases hc : x ∈ closure E.S
      · simp [Observation.hidden,hx,hc,hg.1 (show x ∈ positive ∩ closure E.S from ⟨hx,hc⟩)]
      simp [Observation.hidden,hx,hc]
    simp [Observation.hidden,hx]
  ext i
  rw [Observation.change,Observation.change,moment,moment,
    ←integral_indicator positive_open.measurableSet,
    ←integral_indicator (hidden_open positive_open).measurableSet,e]

theorem comparison (hg : extension_ok E G) (j : Row P) :
    display (selectGauge P s j) E.F - display (selectGauge P s j) G =
      contrast P j ⬝ᵥ Observation.change (panel P s) positive (G-E.F) := by
  have hr (u : Sensor E) : shock E G u.φ = heats E.p E.J u.φ 0 -
      ∫ q in positive, (G-E.F) q ∂recorded E u.φ :=
    shock_eq E.regular.front E.trace (sensing u) (hg.2 u)
  rw [contrast,sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul,
    display,display,hr _,hr _]
  simp only [Observation.change,moment,panel,shock,base_loads]
  ring

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.extended
#print axioms Kasumi.Impact.Atlas.Calorimetry.unmeasured
#print axioms Kasumi.Impact.Atlas.Calorimetry.comparison
