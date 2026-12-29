import ImpactPopulationSite

/-! An integrable nonnegative real weight defines a finite pushforward. Its integral is the weighted surface measurement. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {d : Vec → ℝ} {m : Vec → Plane} {H : Plane → ℝ}

def transport (d : Vec → ℝ) (m : Vec → Plane) : Measure Plane :=
  (volume.withDensity (fun y => ENNReal.ofReal (d y))).map m

theorem finite (hd : Integrable d) (m : Vec → Plane) : IsFiniteMeasure (transport d m) := by
  haveI := isFiniteMeasure_withDensity hd.lintegral_lt_top.ne
  exact Measure.isFiniteMeasure_map _ _

theorem transport_eq (hd : Measurable d) (hp : ∀ y, 0 ≤ d y)
    (hm : Measurable m) (h : Integrable H (transport d m)) :
    Integrable (fun y => d y * H (m y)) ∧
      (∫ y, d y * H (m y)) = ∫ q, H q ∂transport d m := by
  have hi := (integrable_map_measure h.aestronglyMeasurable hm.aemeasurable).mp h
  constructor
  · have hh := (integrable_withDensity_iff_integrable_smul
       (f := fun y => (d y).toNNReal) hd.real_toNNReal).mp hi
    simpa only [NNReal.smul_def,Real.coe_toNNReal _ (hp _),smul_eq_mul,Function.comp_apply] using hh
  · rw [transport,integral_map hm.aemeasurable h.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ENNReal.toReal_ofReal (hp y),smul_eq_mul]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.finite
#print axioms Kasumi.Impact.Atlas.Calorimetry.transport_eq
