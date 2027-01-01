import EvolveSolid
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Reference labels for a common material map. Solid has priority on overlap.
All interfaces are transported sets. No normals, smooth surface parametrization
or finite-perimeter assumption is used for these material partitions. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled Set MeasureTheory
open scoped NNReal

structure Body where
  region : Set Vec
  compact : IsCompact region
  full : region ⊆ closure (interior region)
  water : Set Vec
  object : Set Vec
  wet : MeasurableSet water
  hard : MeasurableSet object
  liquidExtra : ℝ≥0
  solidExtra : ℝ≥0
  rigidity : ℝ≥0
  pressure : ℝ
  positive : 0 < pressure

namespace Body
variable (b : Body)

def solid := b.region ∩ b.object
def liquid := (b.region ∩ b.water) \ b.object
def gas := b.region \ (b.water ∪ b.object)

theorem partition : b.gas ∪ b.liquid ∪ b.solid = b.region ∧ Disjoint b.gas b.liquid ∧
    Disjoint b.gas b.solid ∧ Disjoint b.liquid b.solid := by
  simp only [solid,liquid,gas,Set.disjoint_left]
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    simp only [mem_union, mem_inter_iff, mem_diff]
    tauto
  · exact fun _ h k => h.2 (.inl k.1.2)
  · exact fun _ h k => h.2 (.inr k.2)
  · exact fun _ h k => h.2 k.2

def vol : Measure Vec := volume.restrict b.region
def mass : Measure Vec :=
  b.vol + b.liquidExtra • b.vol.restrict b.liquid + b.solidExtra • b.vol.restrict b.solid
def shear : Measure Vec := b.rigidity • b.vol.restrict b.solid

instance vol_finite : IsFiniteMeasure b.vol :=
  isFiniteMeasure_restrict.mpr b.compact.measure_ne_top
instance mass_finite : IsFiniteMeasure b.mass := by unfold mass; infer_instance
instance shear_finite : IsFiniteMeasure b.shear := by unfold shear; infer_instance

theorem mass_lower : b.vol ≤ b.mass :=
  Measure.le_add_right (Measure.le_add_right le_rfl)

theorem vol_inside : ∀ᵐ x ∂b.vol, x ∈ b.region :=
  ae_restrict_mem b.compact.measurableSet

theorem mass_inside : ∀ᵐ x ∂b.mass, x ∈ b.region := by
  have hz := ae_iff.mp b.vol_inside
  rw [ae_iff,mass,liquid,solid,Measure.add_apply,Measure.add_apply,Measure.smul_apply,
    Measure.smul_apply,Measure.restrict_apply' (b.compact.measurableSet.inter b.wet |>.diff b.hard),
    Measure.restrict_apply' (b.compact.measurableSet.inter b.hard)]
  simp [hz,measure_mono_null inter_subset_left hz]

theorem shear_inside : ∀ᵐ x ∂b.shear, x ∈ b.region := by
  have hz := ae_iff.mp b.vol_inside
  rw [ae_iff,shear,solid,Measure.smul_apply,
    Measure.restrict_apply' (b.compact.measurableSet.inter b.hard)]
  simp [measure_mono_null inter_subset_left hz]

theorem detect {f g : Vec → ℝ} (hf : ContinuousOn f b.region) (hg : ContinuousOn g b.region)
    (h : f =ᵐ[b.mass] g) : EqOn f g b.region :=
  Measure.eqOn_of_ae_eq (ae_mono b.mass_lower h : f =ᵐ[b.vol] g) hf hg b.full

end Body
end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.Body.partition
#print axioms Kasumi.FreeBoundary.Body.mass_lower
#print axioms Kasumi.FreeBoundary.Body.vol_inside
#print axioms Kasumi.FreeBoundary.Body.mass_inside
#print axioms Kasumi.FreeBoundary.Body.shear_inside
#print axioms Kasumi.FreeBoundary.Body.detect
