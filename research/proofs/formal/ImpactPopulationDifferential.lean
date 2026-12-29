import ImpactPopulationDecoder
import ImpactPriceOptimal

/-! Every feasible change of the sensor values on one branch is encoded by a smooth direction. Its small multiples correspond to true caloric laws with identical local probes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

open Kasumi.Impact.Price (charge peak exactOn fee_nonneg)
variable {N : Type} [Fintype N]

abbrev Hidden (P : Protocol E) := Observation.tests (unresolved P)

def responseMap : Hidden P →ₗ[ℝ] Index P → ℝ :=
  letI := panel_finite P s
  LinearMap.pi fun i => (Observation.row (matrix P i)).comp
    (Observation.sense (panel P s) (unresolved P))

def desired : Hidden P →ₗ[ℝ] ℝ :=
  letI := panel_finite P s
  (Observation.row (contrast P none)).comp (Observation.sense (panel P s) (unresolved P))

theorem cancels (c : Index P → ℝ) :
    Observation.Balanced (panel P s) (discrepancy P c) (unresolved P) ↔
      exactOn (responseMap P s) (desired P s) c := by
  haveI := panel_finite P s
  rw [unresolved,←annihilate (panel P s) _ (hidden_open positive_open)]
  have he (g : Hidden P) :
      (∑ i, discrepancy P c i * moment (panel P s) g.val i) =
        desired P s g - c ⬝ᵥ responseMap P s g :=
    residual_eval _ _ _ _
  refine ⟨fun hh g => sub_eq_zero.mp ((he g).symm.trans (hh _ g.property)),?_⟩
  intro h g hg
  exact (he ⟨g,hg⟩).trans (sub_eq_zero.mpr (h ⟨g,hg⟩))

theorem variation (g : Hidden P) :
    ∀ᶠ a in 𝓝 (0:ℝ), observable E (vary E.F g.val a) ∧
      (∀ x ∈ probes P, vary E.F g.val a =ᶠ[𝓝 x] E.F) ∧
      instruments P (vary E.F g.val a) = instruments P E.F - a • responseMap P s g ∧
      display s (vary E.F g.val a) = display s E.F - a * desired P s g := by
  have hg : Observation.Probe (Observation.hidden positive (coverage P)) g.val := g.property
  have hp : Observation.Probe (Observation.hidden positive E.S) g.val :=
    ⟨hg.1,hg.2.1,hg.2.2.trans fun _ hx =>
      ⟨hx.1,fun hs => hx.2 (closure_mono subset_union_left hs)⟩⟩
  filter_upwards [compact_effect E hp,alternatives cone_open E.energy hg] with a ha hc
  have he (j) := response_formula P s ha j
  simp only [probe_change _ E.F hg,dotProduct_smul,smul_eq_mul] at he
  exact ⟨ha,fun x hx => hc.traces x (.inr hx),funext fun i => he (some i),he none⟩

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.cancels
#print axioms Kasumi.Impact.Atlas.Calorimetry.variation
