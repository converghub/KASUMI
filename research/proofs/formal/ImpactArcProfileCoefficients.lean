import ImpactArcProfileSeries

/-! The square-root coefficients have an exact finite telescoping sum. This
also certifies the coefficient budget used for the logarithm. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def h : ℕ → ℝ
  | 0 => 1/2
  | n+1 => h n * (2*(n:ℝ)+1)/(2*n+4)

theorem h_zero : h 0 = 1/2 := rfl

theorem h_pos (n : ℕ) : 0 < h n := by
  induction n with
  | zero => rw [h]; norm_num
  | succ n ih => rw [h]; positivity

theorem h_bounds : UnitCoeffs h := by
  intro n
  refine ⟨(h_pos n).le,?_⟩
  induction n with
  | zero => rw [h]; norm_num
  | succ n ih =>
    rw [h,div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) ih).trans (by linarith)

theorem h_step (n : ℕ) : dc h (n+1) = dc h n - h n/2 := by
  rw [dc,dc,h]
  push_cast
  field_simp
  ring

theorem h_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, h j) = 1-2*dc h n := by
  induction n with
  | zero => norm_num [h_zero,dc]
  | succ n ih => rw [Finset.sum_range_succ,ih,h_step]; ring

theorem h_sum_lt (n : ℕ) : (∑ j ∈ Finset.range n, h j) < 1 := by
  rw [h_sum]
  exact sub_lt_self _ (mul_pos (by norm_num) (mul_pos (by positivity) (h_pos n)))

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.h_zero
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.h_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.h_bounds
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.h_step
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.h_sum
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.h_sum_lt
