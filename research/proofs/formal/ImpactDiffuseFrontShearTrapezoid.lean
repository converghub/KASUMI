import ImpactDiffuseFrontShearQuadrature

/-!
An elementary error bound for midpoint estimates between tangent sums on unequal intervals.
Calibration error is charged by interval length. Approximation error is charged by the change
in slope, which telescopes over the entire table.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Finset

theorem segment_bound {d r u v a p q η : ℝ}
    (hd : 0 ≤ d) (hr : d ≤ r) (hv : u ≤ v) (ha : d*u ≤ a ∧ a ≤ d*v)
    (hp : |p-u| ≤ η) (hq : |q-v| ≤ η) :
    |d*((p+q)/2) - a| ≤ r/2 * (v-u) + d*η := by
  have h := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hv)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hp
  obtain ⟨h₃,h₄⟩ := abs_le.mp hq
  rw [abs_le]
  constructor
  · linarith only [h,ha.2,mul_le_mul_of_nonneg_left h₁ hd,mul_le_mul_of_nonneg_left h₃ hd]
  linarith only [h,ha.1,mul_le_mul_of_nonneg_left h₂ hd,mul_le_mul_of_nonneg_left h₄ hd]

def trapezoids (n : ℕ) (A Q : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), (A (i+1)-A i) * ((Q i+Q (i+1))/2)

theorem sum_bound (n : ℕ) (A E T Q : ℕ → ℝ) (r η : ℝ)
    (ht : T 0 = 0) (hf : T (n+1) = 1)
    (hd : ∀ i ≤ n, 0 ≤ A (i+1)-A i ∧ A (i+1)-A i ≤ r)
    (hm : ∀ i ≤ n, T i < T (i+1))
    (he : ∀ i ≤ n, (A (i+1)-A i)*T i ≤ E (i+1)-E i ∧
      E (i+1)-E i ≤ (A (i+1)-A i)*T (i+1))
    (hq : ∀ i, |Q i - T i| ≤ η) :
    |trapezoids n A Q - (E (n+1)-E 0)| ≤ r/2 + (A (n+1)-A 0)*η := by
  have hh (i : ℕ) (hi : i ∈ range (n+1)) :=
    let h := Nat.le_of_lt_succ (mem_range.mp hi)
    segment_bound (hd i h).1 (hd i h).2 (hm i h).le (he i h) (hq i) (hq (i+1))
  have hs := sum_le_sum hh
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,sum_range_sub,sum_range_sub,hf,ht,
    sub_zero,mul_one] at hs
  rw [trapezoids,←sum_range_sub E,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans hs

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.segment_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.sum_bound
