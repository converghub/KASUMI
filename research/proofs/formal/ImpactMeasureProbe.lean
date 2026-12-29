import ImpactMeasureIdentify
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The set of hidden smooth probes is a vector space. Its moment map is linear. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

open MeasureTheory
variable {ι : Type*} [MeasurableSpace E] [BorelSpace E]
variable (M : ι → Measure E) [∀ i, IsFiniteMeasure (M i)]

def tests (U : Set E) : Submodule ℝ (E → ℝ) where
  carrier := {g | Probe U g}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero,by simp [tsupport]⟩
  add_mem' := by
    intro a b ha hb
    change Probe U a at ha
    change Probe U b at hb
    refine ⟨ha.1.add hb.1,ha.2.1.add hb.2.1,?_⟩
    exact tsupport_add.trans (union_subset ha.2.2 hb.2.2)
  smul_mem' := by
    intro a b hb
    change Probe U b at hb
    have hs := (tsupport_smul_subset_right (fun _ : E => a) b).trans hb.2.2
    refine ⟨contDiff_const.smul hb.1,?_,hs⟩
    exact HasCompactSupport.smul_left (f := fun _ : E => a) hb.2.1

def sense (U : Set E) : tests U →ₗ[ℝ] ι → ℝ where
  toFun g i := ∫ x, g.val x ∂M i
  map_add' := by
    intro a b
    ext i
    exact integral_add (integrable (μ := M i) a.property) (integrable b.property)
  map_smul' := by
    intro a b
    ext i
    exact integral_const_mul (μ := M i) a b.val

omit [MeasurableSpace E] [BorelSpace E] in
theorem decomposition [Fintype ι] (φ : Module.Dual ℝ (ι → ℝ)) (v : ι → ℝ) :
    φ v = ∑ i, φ (Pi.basisFun ℝ ι i) * v i := by
  have he := congrArg φ ((Pi.basisFun ℝ ι).sum_repr v)
  rw [map_sum] at he
  simp only [Pi.basisFun_repr,map_smul,smul_eq_mul] at he
  exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.decomposition
