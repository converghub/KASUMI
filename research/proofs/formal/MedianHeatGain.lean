import MedianHeatBroad
import MedianHeatStrict

/-! The exact width exceeds the moment-based width by an arbitrarily large factor along broad bands. This is a comparison with a sufficient transfer accuracy. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
variable {A : Range}

theorem baseline_positive (hc : 0<c) (hx : 0<x) : 0<baseline c x := by
  have h := extend_strict hc (by positivity : 0<x/2)
    (by norm_num : (1:ℝ)/2∈Ioo (0:ℝ) 1) le_rfl (by positivity : 0<x/2)
  rw [baseline_gap]
  rwa [gap_zero] at h

theorem baseline_strict (hc : 0<c) (hx : x∈Ioo (0:ℝ) 1) :
    baseline c x<peak c (reach (x/4)) := by
  have ht : 0<x/2 := by linarith only [hx.1]
  have hh : (1:ℝ)/2∈Ioo (0:ℝ) 1 := by norm_num
  have hq : x/2∈Icc (0:ℝ) (1/2) := ⟨ht.le,by linarith only [hx.2]⟩
  have he : reach (x/4)=x/2 := by
    rw [reach,min_eq_left (by linarith only [hx.2])]
    ring
  rw [he,baseline_gap]
  exact (extend_strict hc ht hh ht.le (by linarith only [hx.2] : x/2<1-x/2)).trans_le
    (fixed_optimum hc hq (Ioo_subset_Icc_self hh))

theorem goal_window (ha : A.lo<A.hi) (ht : 0<t) (hx : x∈Ioo (0:ℝ) 1) :
    0<rateGoal A 3 t (inflate A x) ∧
      rateGoal A 3 t (inflate A x)<risk A.lo A.hi t (x/4) := by
  have hp : 0<amplitude A.lo A.hi t := div_pos (by positivity) (sub_pos.mpr ha)
  have hc := ratio_pos ha
  rw [goal_formula ha (Ioo_subset_Icc_self hx),risk,error]
  exact ⟨mul_pos hp (div_pos (baseline_positive hc hx.1) (by norm_num)),
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (baseline_strict hc hx) (by norm_num)) hp⟩

theorem fractional_width (ha : A.lo<A.hi) (ht : 0<t) (hx : x∈Ioo (0:ℝ) 1) :
    ∃! w, atBudget A t (rateGoal A 3 t (inflate A x)) w := by
  obtain ⟨hl,hu⟩ := goal_window ha ht hx
  exact width_exists ha ht hl.le (hu.trans_le (maximum ha ht.le (by linarith only [hx.1])))

theorem broad_limits (ha : A.lo<A.hi) (ht : 0<t) (hx : x∈Ioo (0:ℝ) 1)
    (hb : ratio A.lo A.hi≤x/8)
    (hw : atBudget A t (rateGoal A 3 t (inflate A x)) w) :
    x/32<w ∧ w<x/4 := by
  have hp : 0<amplitude A.lo A.hi t := div_pos (by positivity) (sub_pos.mpr ha)
  have hi : risk A.lo A.hi t (x/32)<rateGoal A 3 t (inflate A x) := by
    rw [goal_formula ha (Ioo_subset_Icc_self hx),risk,error]
    exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (broad_peak (ratio_pos ha) hx hb) (by norm_num)) hp
  refine ⟨?_,?_⟩
  · apply lt_of_not_ge
    intro he
    exact not_le.mpr hi (hw.2.symm.trans_le (risk_order ha ht.le hw.1.1 he))
  apply lt_of_not_ge
  intro he
  exact not_le.mpr (goal_window ha ht hx).2
    ((risk_order ha ht.le (by linarith only [hx.1]) he).trans_eq hw.2)

theorem factor_gain (ha : A.lo<A.hi) (ht : 0<t) (hx : x∈Ioo (0:ℝ) 1)
    (hb : ratio A.lo A.hi≤x/8)
    (hw : atBudget A t (rateGoal A 3 t (inflate A x)) w) (hd : 0≤d)
    (he : Median.radius d≤FiniteWidth.CubicWindow.target x) :
    d/(8*x^2)<w := by
  have hp := hx.1
  apply lt_of_le_of_lt _ (broad_limits ha ht hx hb hw).1
  rw [div_le_iff₀ (by positivity)]
  linarith only [old_cap hx hd he]

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.baseline_positive
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.baseline_strict
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.goal_window
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.fractional_width
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.broad_limits
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.factor_gain
