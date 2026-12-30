import ImpactDiffuseFrontEvaluation
import ImpactDiffuseFrontAllocation

/-!
A single compact smooth perturbation localized to an assigned state region and invisible at
every inspected germ. Its amplitude varies on an interval with exactly the same finite
adaptive transcript.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry Observation

variable {D : Regime} (P : Protocol (experiment D)) (s : Gauge (experiment D)) {V : Set Plane}

theorem localized_direction (hv : IsOpen V) (hm : ¬ accessible P s V) :
    ∃ H : Plane → ℝ, Observation.Probe V H ∧
      ∀ᶠ x : ℝ in 𝓝 0, observable (experiment D) (vary (energy D) H x) ∧
        logbook P (vary (energy D) H x) = logbook P (energy D) ∧
        display s (vary (energy D) H x) = display s (energy D) + x := by
  haveI := panel_finite P s
  have hw : IsOpen (Observation.hidden positive (coverage P) ∩ V) :=
    (hidden_open positive_open).inter hv
  obtain ⟨v,ha,hx,hu⟩ := missed (panel P s) (contrast P none) (matrix P) hw hm
  obtain ⟨g,hg,he⟩ := (synthesize _ hw).mp ha
  let m := contrast P none ⬝ᵥ v
  let k := -(m⁻¹)
  let H : Plane → ℝ := k • g
  have hh : Observation.Probe (Observation.hidden positive (coverage P) ∩ V) H :=
    (tests _).smul_mem k (show g ∈ tests _ from hg)
  have hc : Observation.Probe (Observation.hidden positive (coverage P)) H :=
    ⟨hh.1,hh.2.1,hh.2.2.trans inter_subset_left⟩
  have hp : Observation.Probe (Observation.hidden positive (experiment D).S) H :=
    ⟨hc.1,hc.2.1,hc.2.2.trans fun _ h =>
      ⟨h.1,fun hs => h.2 (closure_mono subset_union_left hs)⟩⟩
  have hr : moment (panel P s) H = k • v := by
    funext i
    rw [← he]
    exact integral_const_mul k g
  refine ⟨H,⟨hh.1,hh.2.1,hh.2.2.trans inter_subset_right⟩,?_⟩
  filter_upwards [compact_effect (experiment D) hp,alternatives cone_open (tight D) hc] with x ho hl
  refine ⟨ho,(data_equiv P s ho).mpr ⟨?_,hl.traces⟩,?_⟩
  · intro j
    rw [probe_change _ _ hc,hr,dotProduct_smul,dotProduct_smul,hx,smul_zero,smul_zero]
  change display (selectGauge P s none) (vary (experiment D).F H x) = _
  rw [response_formula P s ho,probe_change _ _ hc,hr,dotProduct_smul,dotProduct_smul]
  change display s (energy D) - x * (-(m⁻¹) * m) = _
  rw [neg_mul,inv_mul_cancel₀ (show m ≠ 0 from hu),mul_neg_one,sub_neg_eq_add]

theorem unaltered (D : Regime) {H : Plane → ℝ} (hh : Observation.Probe V H) (x : ℝ) (q : Plane) (hq : q ∉ V) :
    vary (energy D) H x =ᶠ[𝓝 q] (energy D) := by
  have hn : q ∉ tsupport H := mt (@hh.2.2 q) hq
  filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hn] with y hy
  simp [vary,hy]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.localized_direction
#print axioms Kasumi.Impact.Atlas.DiffuseFront.unaltered
