import ImpactMeasureContrasts
import Mathlib.Analysis.Convex.Cone.Extension

/-! Exact joint support of correlated instrument and ledger noise. Columns may coincide or vanish. -/
noncomputable section
namespace Kasumi.Impact.Price
open Set Filter
open scoped Topology
open Envelope.Observation (row decomposition)

variable {X I N : Type*} [AddCommGroup X] [Module ℝ X] [Fintype I] [Fintype N]
variable (A : X →ₗ[ℝ] I → ℝ) (q : X →ₗ[ℝ] ℝ)
variable (B : (N → ℝ) →ₗ[ℝ] I → ℝ) (z : (N → ℝ) →ₗ[ℝ] ℝ)

def fee (z : (N → ℝ) →ₗ[ℝ] ℝ) := ∑ j, |z (Pi.basisFun ℝ N j)|

def gap (c : I → ℝ) := (row c).comp B - z

def charge (c : I → ℝ) := fee (gap B z c)

theorem fee_nonneg : 0 ≤ fee z :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem fee_bound {ξ : N → ℝ} (hn : ‖ξ‖ ≤ 1) : |z ξ| ≤ fee z := by
  rw [decomposition]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (((Real.norm_eq_abs _).ge.trans
    (norm_le_pi_norm ξ i)).trans hn)

theorem fee_attained : ∃ ξ : N → ℝ, ‖ξ‖ ≤ 1 ∧ z ξ = fee z := by
  let ξ := fun i => if 0 ≤ z (Pi.basisFun ℝ N i) then (1:ℝ) else -1
  refine ⟨ξ,(pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_),?_⟩
  · unfold ξ
    split <;> simp
  rw [decomposition]
  apply Finset.sum_congr rfl
  intro i _
  unfold ξ
  split
  · next h => rw [mul_one,abs_of_nonneg h]
  next h => rw [mul_neg,mul_one,abs_of_neg (lt_of_not_ge h)]

def exactOn (c : I → ℝ) := ∀ x, q x = c ⬝ᵥ A x

def bounded (r : ℝ) :=
  ∀ x ξ, A x = B ξ → |q x - z ξ| ≤ r * ‖ξ‖

def price (r : ℝ) := ∃ c, exactOn A q c ∧ charge B z c ≤ r

omit [Fintype N] in
theorem gap_eq (c : I → ℝ) (ξ : N → ℝ) : gap B z c ξ = c ⬝ᵥ B ξ - z ξ := rfl

theorem scaled (ξ : N → ℝ) : |z ξ| ≤ fee z * ‖ξ‖ := by
  rw [decomposition,fee,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).ge.trans
    (norm_le_pi_norm ξ i)) (abs_nonneg _)

theorem sound {r : ℝ} (h : price A q B z r) : bounded A q B z r := by
  obtain ⟨c,hc,hr⟩ := h
  intro x ξ he
  rw [hc,he,←gap_eq]
  exact (scaled _ ξ).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

theorem factor {D : Type*} [AddCommGroup D] [Module ℝ D]
    (L : D →ₗ[ℝ] I → ℝ) (f : D →ₗ[ℝ] ℝ) (h : ∀ x, L x = 0 → f x = 0) :
    ∃ c, exactOn L f c := by
  let v (i : I) := (LinearMap.proj i).comp L
  have hk : ⨅ i, LinearMap.ker (v i) ≤ LinearMap.ker f := by
    intro x hx
    exact h x (funext fun i => (Submodule.mem_iInf _).mp hx i)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hk)
  refine ⟨c,fun x => ?_⟩
  have hv := DFunLike.congr_fun hc x
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hv
  exact hv.symm

end Kasumi.Impact.Price
#print axioms Kasumi.Impact.Price.fee_nonneg
#print axioms Kasumi.Impact.Price.fee_bound
#print axioms Kasumi.Impact.Price.fee_attained
#print axioms Kasumi.Impact.Price.gap_eq
#print axioms Kasumi.Impact.Price.scaled
#print axioms Kasumi.Impact.Price.sound
#print axioms Kasumi.Impact.Price.factor
