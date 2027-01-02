import medium_rv_number_atan
import Mathlib.Data.Real.Pi.Bounds

/-! A rational bracket in the translated coordinate u = t - 1. The
decimal endpoints are exact rationals and all inequalities are strict. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Real

def lowerTime : ℝ := 0.68780724030480
def upperTime : ℝ := 0.68780724030481

theorem number_width : upperTime - lowerTime = 1/100000000000000 := by
  norm_num [lowerTime, upperTime]

theorem number_left : 0 < gap 1 lowerTime := by
  rw [gap_one_reduced (by norm_num [lowerTime] : 0 ≤ lowerTime), sub_pos]
  have h := atan_enclosure (show 0 ≤ (1-lowerTime)/(1+lowerTime) by norm_num [lowerTime])
  refine h.2.trans_lt (lt_trans ?_
    (add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right pi_gt_d20 (by norm_num : (0:ℝ)<2))))
  norm_num [lowerTime, atanUpper]

theorem number_right : gap 1 upperTime < 0 := by
  rw [gap_one_reduced (by norm_num [upperTime] : 0 ≤ upperTime), sub_neg]
  have h := atan_enclosure (show 0 ≤ (1-upperTime)/(1+upperTime) by norm_num [upperTime])
  refine lt_of_lt_of_le (lt_trans
    (add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right pi_lt_d20 (by norm_num : (0:ℝ)<2)))
    ?_) h.1
  norm_num [upperTime, atanUpper]

theorem number_signs :
    0 < lowerTime ∧ 0 < gap 1 lowerTime ∧ gap 1 upperTime < 0 ∧ lowerTime < upperTime :=
  ⟨by norm_num [lowerTime], number_left, number_right, by norm_num [lowerTime, upperTime]⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.number_width
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.number_left
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.number_right
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.number_signs
