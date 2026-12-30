import ImpactDiffuseFrontEvaluation

/-!
The mixed-state traces of separate detectors never overlap. Evaluating their signed measures
on these compact arcs gives an exact diagonal matrix.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry

variable (D : Regime) (a b : ℝ)

def arc := hiddenState D '' Icc a b

theorem compact_arc : IsCompact (arc D a b) := isCompact_Icc.image (hidden_continuous D)

theorem in_band {z : Vec} : projection D z ∈ arc D a b ↔ z 1 ∈ Icc a b := by
  exact (hidden_injective D).mem_set_image

theorem supported : recorded (experiment D) (sensor D a b).φ (arc D a b) = ENNReal.ofReal (D.m * (b-a)) := by
  have h : projection D ⁻¹' arc D a b ∩ band a b = band a b :=
    inter_eq_right.mpr (fun z hz => (in_band D a b).mpr ⟨hz.1 1,hz.2 1⟩)
  rw [projected_band,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (projected D).measurable (compact_arc D a b).measurableSet,
    Measure.restrict_apply' (show MeasurableSet (band a b) from measurableSet_Icc),h,volume_band,
    ENNReal.ofReal_mul D.m_pos.le]

theorem excluded (c d : ℝ) (h : Disjoint (Icc a b) (Icc c d)) :
    recorded (experiment D) (sensor D a b).φ (arc D c d) = 0 := by
  have he : projection D ⁻¹' arc D c d ∩ band a b = ∅ := by
    apply subset_empty_iff.mp
    intro z hz
    exact (Set.disjoint_left.mp h) (a:=z 1) ⟨hz.2.1 1,hz.2.2 1⟩ ((in_band D c d).mp hz.1)
  rw [projected_band,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (projected D).measurable (compact_arc D c d).measurableSet,
    Measure.restrict_apply' (show MeasurableSet (band a b) from measurableSet_Icc),he,measure_empty,mul_zero]

theorem empty_band : recorded (experiment D) (sensor D a a).φ = 0 :=
  Measure.measure_univ_eq_zero.mp (by simp [weight])

theorem response_band (B : Set Plane) :
    response (differential D a b) B =
      (recorded (experiment D) (sensor D a b).φ B).toReal := by
  simp [response,differential,Measure.real,empty_band]

theorem diagonal (h : a < b) : response (differential D a b) (arc D a b) = D.m*(b-a) := by
  rw [response_band,supported,ENNReal.toReal_ofReal (mul_pos D.m_pos (sub_pos.mpr h)).le]

theorem off_diagonal (c d : ℝ) (h : Disjoint (Icc a b) (Icc c d)) :
    response (differential D a b) (arc D c d) = 0 := by
  rw [response_band,excluded D a b c d h,ENNReal.toReal_zero]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.compact_arc
#print axioms Kasumi.Impact.Atlas.DiffuseFront.in_band
#print axioms Kasumi.Impact.Atlas.DiffuseFront.supported
#print axioms Kasumi.Impact.Atlas.DiffuseFront.excluded
#print axioms Kasumi.Impact.Atlas.DiffuseFront.empty_band
#print axioms Kasumi.Impact.Atlas.DiffuseFront.response_band
#print axioms Kasumi.Impact.Atlas.DiffuseFront.diagonal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.off_diagonal
