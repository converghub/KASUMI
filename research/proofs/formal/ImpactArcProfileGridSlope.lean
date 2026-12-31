import ImpactArcProfilePerturb

/-! Error propagation through the actual triangular integer array and its
integer convolutions. It applies to either directed division. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def accum (u : Bool) (S : ℤ) (P : ℕ → ℤ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, gridD u S P j * P (n-1-j)

variable {S : ℤ} {δ : ℝ} {P : ℕ → ℤ} {c : ℕ → ℝ}
variable (u : Bool) (ht : Perturbation S δ P c)

include ht

theorem cross_gap {n : ℕ}
    (ih : ∀ j < n, |(gridD u S P j:ℝ)-S*dc (logCoeff c) j| ≤ growth j*δ) :
    |(divide u (accum u S P n) S:ℝ)-S*cross (logCoeff c) c n| ≤
      δ + (∑ j ∈ Finset.range n, major j)*δ := by
  refine (abs_sub_le _ ((accum u S P n:ℝ)/S) _).trans
    (add_le_add ((divide_gap u _ ht.positive).trans ht.unit) ?_)
  rw [accum,Int.cast_sum,Finset.sum_div,cross,Finset.mul_sum,←Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [Int.cast_mul]
  exact product_gap ht (ih _ (Finset.mem_range.mp hj)) _

theorem slope_gap (n : ℕ) :
    |(gridD u S P n:ℝ)-S*dc (logCoeff c) n| ≤ growth n*δ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [gridD_formula,Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,
      recurrence,mul_add,add_sub_add_comm]
    apply (abs_add_le _ _).trans
    apply (add_le_add (leading_gap ht n) (cross_gap u ht ih)).trans
    rw [←add_assoc,show ((n:ℝ)+1)*δ+δ = ((n:ℝ)+2)*δ by ring,←add_mul]
    exact mul_le_mul_of_nonneg_right (major_sum _) (le_trans zero_le_one ht.unit)

theorem contribution_gap (n : ℕ) :
    |(divide u (gridD u S P n) (denom n):ℝ)-S*(logCoeff c n*weight n)| ≤
      1 + (growth n / (denom n:ℝ))*δ := by
  have hd : (0:ℝ) < denom n := by exact_mod_cast denom_pos n
  refine (abs_sub_le _ ((gridD u S P n:ℝ)/(denom n:ℝ)) _).trans
    (add_le_add (divide_gap u _ (denom_pos n)) ?_)
  rw [←weighted_slope,←sub_div,abs_div,abs_of_pos hd,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (slope_gap u ht n) hd.le

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.cross_gap
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.slope_gap
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.contribution_gap
