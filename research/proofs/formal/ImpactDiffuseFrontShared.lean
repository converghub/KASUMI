import ImpactDiffuseFrontCertificate

/-! The baseline potential, elastic energy and protected set depend only on the material.
One alternative law is valid for all incident Mach numbers and boost velocities together. -/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry

variable (D : Regime) {G : Plane → ℝ}

theorem correction_bound (hg : law (experiment D) G) (y : ℝ) :
    |(G - energy D) (hiddenState D y)| ≤ D.input / D.m := by
  have hh := front_positive D hg y
  have hw := work_positive D hg y
  rw [frontHeat] at hh
  rw [frontWork] at hw
  rw [le_div_iff₀ D.m_pos,mul_comm,←abs_of_pos D.m_pos,←abs_mul,abs_le,Regime.input]
  constructor <;> linarith only [hh,hw,D.work_pos,D.heat_pos]

theorem automatically (hg : law (experiment D) G) : observable (experiment D) G := by
  classical
  refine ⟨hg,fun s => ?_⟩
  haveI := finite_sensor s
  have hc : ContinuousOn (G - energy D) positive :=
    (show ContinuousOn G positive from fun x h =>
      (hg.stable x h).1.smooth.continuousAt.continuousWithinAt).sub
      (fun x h => (tight D x h).1.smooth.continuousAt.continuousWithinAt)
  have hm : Measurable (positive.indicator (G - energy D)) :=
    hc.measurable_piecewise continuousOn_const positive_open.measurableSet
  apply (integrable_indicator_iff positive_open.measurableSet).mp
  apply (integrable_const (D.input / D.m)).mono' hm.aestronglyMeasurable
  rw [transport_formula,Calorimetry.transport]
  apply (ae_map_iff (projected D).measurable.aemeasurable
    (p:=fun p => ‖positive.indicator (G - energy D) p‖ ≤ D.input / D.m)
    (measurableSet_le hm.norm measurable_const)).mpr
  apply Eventually.of_forall
  intro y
  rw [projection,indicator_of_mem (unseen D (y 1)).1,Real.norm_eq_abs]
  exact correction_bound D hg _

theorem shared_law (E : Regime) (he : D.toMedium = E.toMedium) (hg : law (experiment D) G) :
    law (experiment E) G := by
  cases D
  cases E
  cases he
  exact hg

def Universal (w : Medium) (G : Plane → ℝ) :=
  ∀ E : Regime, E.toMedium = w → Certified E G

theorem universal (hg : law (experiment D) G) : Universal D.toMedium G :=
  fun E he => certificate E G (accounting (automatically E (shared_law D E he.symm hg)))

theorem baseline : Universal D.toMedium (energy D) :=
  universal D (Calorimetry.base_law (experiment D))

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.correction_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.automatically
#print axioms Kasumi.Impact.Atlas.DiffuseFront.shared_law
#print axioms Kasumi.Impact.Atlas.DiffuseFront.universal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.baseline
