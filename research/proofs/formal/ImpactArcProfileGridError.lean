import ImpactArcProfileGridSlope

/-! Integrated roundoff in a finite log mean. In exact parameter arithmetic
only (n+2)/S survives, even though the integer slopes need not be bounded
uniformly in n. Perturbed parameters enter through their absolute errors. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable {S : ℤ} {δ : ℝ} {P : ℕ → ℤ} {c : ℕ → ℝ}
variable (u : Bool) (n : ℕ)

theorem summed_gap (ht : Perturbation S δ P c) :
    |((∑ j ∈ Finset.range n, divide u (gridD u S P j) (denom j):ℤ):ℝ)
        - S*moments (logCoeff c) n| ≤ n+2*δ := by
  rw [Int.cast_sum,moments,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun j _ => contribution_gap u ht j)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    ←Finset.sum_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (integrated_growth _)
    (le_trans zero_le_one ht.unit)) _

theorem grid_gap {a b t w : ℝ} (ht : Perturbation S δ (gridCoeff u S t w) (coeff a b)) :
    |gridMean u S t w n - moments (logCoeff (coeff a b)) n| ≤ (n+2*δ)/(S:ℝ) := by
  have hs : (0:ℝ) < S := by exact_mod_cast ht.positive
  rw [gridMean,div_sub' hs.ne',abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right (summed_gap u n ht) hs.le

variable (hS : 0 < S) {a b t w : ℝ} (hc : Budget (coeff a b))

include hS hc

theorem parametric_gap (he : 1+(S:ℝ)*(|t-a| + |w-b|) ≤ S/2) :
    |gridMean u S t w n - moments (logCoeff (coeff a b)) n| ≤
      (n+2:ℝ)/(S:ℝ) + 2*(|t-a| + |w-b|) := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hr : Perturbation S (1+(S:ℝ)*(|t-a|+|w-b|)) (gridCoeff u S t w) (coeff a b) :=
    ⟨hS,le_add_of_nonneg_right (by positivity),he,hc,coeff_gap u hS t w a b⟩
  apply (grid_gap u n hr).trans
  exact le_of_eq (by field_simp; ring)

theorem exact_gap (hs : 2 ≤ S) :
    |gridMean u S a b n - moments (logCoeff (coeff a b)) n| ≤ (n+2:ℝ)/(S:ℝ) := by
  have h : 1+(S:ℝ)*(|a-a| + |b-b|) ≤ S/2 := by
    have hp : (2:ℝ) ≤ S := by exact_mod_cast hs
    simp only [sub_self,abs_zero,add_zero,mul_zero]
    linarith
  simpa using parametric_gap u n hS hc h

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.summed_gap
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.grid_gap
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.parametric_gap
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.exact_gap
