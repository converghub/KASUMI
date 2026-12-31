import ImpactDiffuseFrontShearSignal

/-!
Midpoint of lower and upper tangent sums. The sums use only the n interior samples from n+1
equal increments. The initial derivative may be unknown because positivity and a known final
derivative suffice for the certificate.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Finset

variable (n : ℕ) (δ : ℝ) (E T : ℕ → ℝ)

theorem tangent_sums (hd : 0 < δ) (h₀ : 0 < T 0) (h₁ : T (n+1) = 1)
    (h : ∀ i ≤ n, δ*T i < E (i+1)-E i ∧ E (i+1)-E i < δ*T (i+1)) :
    δ * (∑ i ∈ range n, T (i+1)) < E (n+1)-E 0 ∧
    E (n+1)-E 0 < δ * ((∑ i ∈ range n, T (i+1)) + 1) := by
  have hn : (range (n+1)).Nonempty := nonempty_range_iff.mpr n.succ_ne_zero
  constructor
  · have hl := sum_lt_sum_of_nonempty hn (fun i hi =>
      (h i (Nat.le_of_lt_succ (mem_range.mp hi))).1)
    rw [sum_range_sub,←Finset.mul_sum,sum_range_succ'] at hl
    exact lt_trans (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ h₀) hd) hl
  have hr := sum_lt_sum_of_nonempty hn (fun i hi =>
    (h i (Nat.le_of_lt_succ (mem_range.mp hi))).2)
  rw [sum_range_sub,←Finset.mul_sum,sum_range_succ,h₁] at hr
  exact hr

theorem sample_sum_error (q p : ℕ → ℝ) (η : ℝ) (h : ∀ i < n, |q i - p i| ≤ η) :
    |(∑ i ∈ range n, q i) - (∑ i ∈ range n, p i)| ≤ n * η := by
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_range,nsmul_eq_mul] using
    (sum_le_card_nsmul (range n) (fun i => |q i - p i|) η
      (fun i hi => h i (mem_range.mp hi)))

theorem interior_estimate (hd : 0 < δ) (h₀ : 0 < T 0) (h₁ : T (n+1) = 1)
    (h : ∀ i ≤ n, δ*T i < E (i+1)-E i ∧ E (i+1)-E i < δ*T (i+1))
    (q : ℕ → ℝ) (η : ℝ) (hq : ∀ i < n, |q i-T (i+1)| ≤ η) :
    |δ * ((∑ i ∈ range n, q i)+1/2) - (E (n+1)-E 0)| < δ * (1/2 + n*η) := by
  obtain ⟨hl,hr⟩ := tangent_sums n δ E T hd h₀ h₁ h
  obtain ⟨h₃,h₄⟩ := abs_le.mp (sample_sum_error n q (fun i => T (i+1)) η hq)
  rw [abs_lt]
  constructor
  · linarith only [hr,mul_le_mul_of_nonneg_left h₃ hd.le]
  linarith only [hl,mul_le_mul_of_nonneg_left h₄ hd.le]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.tangent_sums
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.sample_sum_error
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.interior_estimate
