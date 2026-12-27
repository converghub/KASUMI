import MedianHeatJoint
import MedianHeatLower

/-! Exact least simultaneous absolute error, before any reading, for the prescribed train with three unresolved pressures. Strict improvement up to tolerance one quarter. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Kasumi.BuriedFV
variable {A : Range} {J : List ℝ} {S T : Train A}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem joint_exact (ha : A.lo<A.hi) (hs : Schedule A J) (hd : 0≤d) :
    Lobe.solves D g y₀ α L hL A 2 J d r ↔ risk A.lo A.hi J.sum d≤r :=
  ⟨lower D g y₀ α L hL ha hs hd,fun h => apply_list D g y₀ α L hL
    (upper D g y₀ α L hL ha hs h)⟩

theorem median_joint_exact (ha : A.lo<A.hi) (hs : Schedule A J) (hd : 0≤d) :
    sixMedian D g y₀ α L hL A J d r ↔ risk A.lo A.hi J.sum d≤r :=
  ⟨fun h => lower D g y₀ α L hL ha hs hd (apply_list D g y₀ α L hL h),
    upper D g y₀ α L hL ha hs⟩

theorem minimax (ha : A.lo<A.hi) (hs : Schedule A J) (hd : 0≤d) :
    IsLeast {B : ℝ | Lobe.solves D g y₀ α L hL A 2 J d B} (risk A.lo A.hi J.sum d) ∧
    IsLeast {B : ℝ | sixMedian D g y₀ α L hL A J d B} (risk A.lo A.hi J.sum d) :=
  ⟨⟨(joint_exact D g y₀ α L hL ha hs hd).mpr le_rfl,
      fun _ h => (joint_exact D g y₀ α L hL ha hs hd).mp h⟩,
    ⟨(median_joint_exact D g y₀ α L hL ha hs hd).mpr le_rfl,
      fun _ h => (median_joint_exact D g y₀ α L hL ha hs hd).mp h⟩⟩

theorem risk_increases (ha : A.lo<A.hi) (ht : 0<t) (hd : 0≤d) (h : d<r) (hr : r≤1/4) :
    risk A.lo A.hi t d<risk A.lo A.hi t r :=
  mul_lt_mul_of_pos_left (scalar_strict (ratio_pos ha) hd h hr)
    (div_pos (by positivity) (sub_pos.mpr ha))

theorem risk_saturated (ha : A.lo<A.hi) (h : 1/4≤d) (t : ℝ) :
    risk A.lo A.hi t d=amplitude A.lo A.hi t*span (ratio A.lo A.hi) (1/2) (1/2)/2 := by
  rw [risk,scalar_plateau (ratio_pos ha) h,mul_div_assoc]

theorem risk_zero (l h t : ℝ) : risk l h t 0=0 := by
  norm_num [risk,error,reach,peak_zero]

theorem risk_order (ha : A.lo<A.hi) (ht : 0≤t) (hd : 0≤d) (h : d≤r) :
    risk A.lo A.hi t d≤risk A.lo A.hi t r := by
  have hl := (reach_bounds hd).1
  have hu := (reach_bounds (hd.trans h)).2.1
  have hp : reach d≤reach r := min_le_min (by linarith only [h]) le_rfl
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (peak_mono (ratio_pos ha) hl hp hu) (by norm_num))
    (amp_nonneg ha ht)

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.joint_exact
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.median_joint_exact
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.minimax
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.risk_increases
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.risk_saturated
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.risk_zero
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.risk_order
