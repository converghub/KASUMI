import ImpactMeasureImage

/-! Row operations on linear sensors, valid for coincident populations and redundant rows. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def residual (w : ι → ℝ) (A : κ → ι → ℝ) (c : κ → ℝ) :=
  w - ∑ j, c j • A j

theorem residual_eval (w : ι → ℝ) (A : κ → ι → ℝ) (c : κ → ℝ) (v : ι → ℝ) :
    residual w A c ⬝ᵥ v = w ⬝ᵥ v - ∑ j, c j * (A j ⬝ᵥ v) := by
  simp only [residual,dotProduct,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))]

def row (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := w ⬝ᵥ v
  map_add' := dotProduct_add w
  map_smul' a v := dotProduct_smul a w v

theorem factors {X : Type*} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ι → ℝ) (w : ι → ℝ) (A : κ → ι → ℝ)
    (h : ∀ x, (∀ j, A j ⬝ᵥ L x = 0) → w ⬝ᵥ L x = 0) :
    ∃ c, ∀ x, residual w A c ⬝ᵥ L x = 0 := by
  let P (j : κ) := (row (A j)).comp L
  have hK : ⨅ j, LinearMap.ker (P j) ≤ LinearMap.ker ((row w).comp L) :=
    fun x hx => h x ((Submodule.mem_iInf _).mp hx)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hK)
  refine ⟨c,fun x => ?_⟩
  rw [residual_eval,sub_eq_zero]
  have hv := DFunLike.congr_fun hc x
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hv
  exact hv.symm

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.residual_eval
#print axioms Kasumi.Impact.Envelope.Observation.factors
