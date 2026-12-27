import MedianHeatForms
import MedianHeatSurface

/-! A cleared level polynomial and its slope at contact with the true reciprocal gap. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def penalty {K : Type} [_root_.Field K] (c q B : K) :=
  level (B-fall c 1) q (firstQ c q) (secondQ c q)

theorem first_quad (c q b : ℝ) :
    quad (firstQ c q) b=left c q b*(left c q b+q) := by
  simp only [quad,firstQ,left]
  ring

theorem second_quad (c q b : ℝ) :
    quad (secondQ c q) b=right c q b*(right c q b+(1-q)) := by
  simp only [quad,secondQ,right]
  ring

theorem first_linear (c q b : ℝ) :
    linear (firstQ c q) b=(1-q)*(2*left c q b+q) := by
  simp only [linear,firstQ,left]
  ring

theorem second_linear (c q b : ℝ) :
    linear (secondQ c q) b= -q*(2*right c q b+(1-q)) := by
  simp only [linear,secondQ,right]
  ring

theorem quad_pos (hc : 0<c) (hq : q∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    0<quad (firstQ c q) b ∧ 0<quad (secondQ c q) b := by
  have hx := left_pos hc hq.2 hb.1
  have hy := right_pos hc hq.1 hb.2
  rw [first_quad,second_quad]
  exact ⟨mul_pos hx (add_pos_of_pos_of_nonneg hx hq.1),
    mul_pos hy (add_pos_of_pos_of_nonneg hy (sub_nonneg.mpr hq.2))⟩

theorem fall_value (hx : 0<x) (hh : 0≤h) : fall x h=h/(x*(x+h)) := by
  have hp := add_pos_of_pos_of_nonneg hx hh
  unfold fall pole
  field_simp

theorem span_value (hc : 0<c) (hq : q∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    span c q b=fall c 1-q/quad (firstQ c q) b-(1-q)/quad (secondQ c q) b := by
  rw [rearrange,first_quad,second_quad,fall_value (left_pos hc hq.2 hb.1) hq.1,
    fall_value (right_pos hc hq.1 hb.2) (sub_nonneg.mpr hq.2)]

theorem score_value (hc : 0<c) (hq : q∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    score c q b=(2*left c q b+q)/(quad (firstQ c q) b)^2-
      (2*right c q b+(1-q))/(quad (secondQ c q) b)^2 := by
  rw [score,secant,first_quad,second_quad,kernel_diag (left_pos hc hq.2 hb.1) hq.1,
    kernel_diag (right_pos hc hq.1 hb.2) (sub_nonneg.mpr hq.2)]

theorem penalty_value (hc : 0<c) (hq : q∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) (B : ℝ) :
    poly (penalty c q B) b=(B-span c q b)*quad (firstQ c q) b*quad (secondQ c q) b := by
  obtain ⟨hx,hy⟩ := quad_pos hc hq hb
  rw [penalty,level_value,span_value hc hq hb]
  field_simp
  ring

theorem penalty_diff (hc : 0<c) (hq : q∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    diff (penalty c q (span c q b)) b=
      -q*(1-q)*score c q b*quad (firstQ c q) b*quad (secondQ c q) b := by
  obtain ⟨hx,hy⟩ := quad_pos hc hq hb
  rw [penalty,level_diff,span_value hc hq hb,score_value hc hq hb,first_linear,second_linear]
  field_simp
  ring

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.first_quad
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.second_quad
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.first_linear
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.second_linear
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.quad_pos
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.fall_value
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.span_value
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.score_value
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.penalty_value
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.penalty_diff
