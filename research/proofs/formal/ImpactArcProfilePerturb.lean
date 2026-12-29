import ImpactArcProfileGrowth
import ImpactArcProfileRound

/-! All perturbations below are measured in integer units before the final
division by S. No signs or mass budgets are imposed on the rounded input. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

structure Perturbation (S : ℤ) (δ : ℝ) (P : ℕ → ℤ) (c : ℕ → ℝ) : Prop where
  positive : 0 < S
  unit : 1 ≤ δ
  small : δ ≤ S/2
  exactMass : Budget c
  input : ∀ k, |(P k:ℝ)-S*c k| ≤ δ

variable {S : ℤ} {δ : ℝ} {P : ℕ → ℤ} {c : ℕ → ℝ}
variable (ht : Perturbation S δ P c)

include ht

theorem divided_input (k : ℕ) : |(P k:ℝ)/S| ≤ 3/2 := by
  have hs : (0:ℝ) < S := by exact_mod_cast ht.positive
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
  have hq : |(S:ℝ)*c k| ≤ S := by
    rw [abs_mul,abs_of_pos hs,abs_of_nonneg (ht.exactMass.nonneg k)]
    exact mul_le_of_le_one_right hs.le (budget_unit ht.exactMass k).2
  linarith only [abs_sub_abs_le_abs_sub (P k:ℝ) (S*c k),ht.input k,hq,ht.small]

theorem abs_slope (j : ℕ) : |dc (logCoeff c) j| ≤ j+1 := by
  have hv := log_unit c ht.exactMass j
  rw [dc,abs_mul,abs_of_pos (show 0 < (j:ℝ)+1 by positivity),abs_of_nonneg hv.1]
  exact mul_le_of_le_one_right (by positivity) hv.2

theorem product_gap {A : ℝ} {j : ℕ}
    (ha : |A-S*dc (logCoeff c) j| ≤ growth j*δ) (k : ℕ) :
    |A*P k/S-S*(dc (logCoeff c) j*c k)| ≤ major j*δ := by
  have hs : (0:ℝ) < S := by exact_mod_cast ht.positive
  have hv : 0 ≤ δ := le_trans zero_le_one ht.unit
  rw [show A*P k/S-S*(dc (logCoeff c) j*c k) =
      (A-S*dc (logCoeff c) j)*((P k:ℝ)/S) + dc (logCoeff c) j*(P k-S*c k)
      by field_simp; ring,major,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,mul_right_comm (growth j)]
    exact mul_le_mul ha (divided_input ht k) (abs_nonneg _) (by unfold growth; positivity)
  · rw [abs_mul]
    exact mul_le_mul (abs_slope ht j) (ht.input k) (abs_nonneg _) (by positivity)

theorem leading_gap (n : ℕ) :
    |((n:ℝ)+1)*(P n:ℝ)-S*dc c n| ≤ ((n:ℝ)+1)*δ := by
  rw [dc,mul_left_comm (S:ℝ),←mul_sub,abs_mul,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  exact mul_le_mul_of_nonneg_left (ht.input _) (by positivity)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.divided_input
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.abs_slope
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.product_gap
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.leading_gap
