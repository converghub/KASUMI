import ImpactArcProfileGridMean

/-! A geometric majorant for the roundoff recurrence grows more slowly than
4^n. After transverse integration its contribution is bounded independently
of the truncation depth. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def growth (n : ℕ) : ℝ := 2*3^(n+1)
def major (n : ℕ) : ℝ := growth n*(3/2) + (n+1:ℝ)
def decays (n : ℕ) : ℝ := 2*(3/4:ℝ)^n

variable (n : ℕ)

theorem growth_step : growth (n+1) = 3*growth n := by
  rw [growth,growth,pow_succ _ (n+1)]
  ring

theorem growth_linear : 2*(n+2:ℝ) ≤ growth n := by
  induction n with
  | zero => norm_num [growth]
  | succ n ih => rw [growth_step]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]

theorem major_sum : ((n:ℝ)+2) + ∑ j ∈ Finset.range n, major j ≤ growth n := by
  induction n with
  | zero => norm_num [growth]
  | succ n ih =>
    rw [growth_step,Finset.sum_range_succ,major]
    push_cast
    linarith [growth_linear n]

theorem weighted_growth : growth n / (denom n:ℝ) ≤ decays n - decays (n+1) := by
  have hd : (3:ℝ)*4^(n+1) ≤ denom n := by
    rw [denom]
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ growth n / (3*4^(n+1):ℝ) :=
      div_le_div_of_nonneg_left (by unfold growth; positivity) (by positivity) hd
    _ = _ := by
      rw [growth,decays,decays,pow_succ _ n,pow_succ _ n,pow_succ _ n,div_pow]
      ring

theorem integrated_growth : (∑ j ∈ Finset.range n, growth j / (denom j:ℝ)) ≤ 2 := by
  have hh := Finset.sum_le_sum (s := Finset.range n) (fun j _ => weighted_growth j)
  rw [Finset.sum_range_sub' decays n] at hh
  have he : 0 ≤ decays n := by unfold decays; positivity
  exact hh.trans ((sub_le_self (decays 0) he).trans (by norm_num [decays]))

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.growth_step
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.growth_linear
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.major_sum
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.weighted_growth
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.integrated_growth
