import medium_rv_base

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Set Filter
open scoped Topology NNReal


open Radial
variable {c : ℝ}

def weight (c r : ℝ) := r^2 / Radial.scale c r

def gap (c u : ℝ) := (1+u^3)/(3*Radial.scale c u) - ∫ r in (-1:ℝ)..u, weight c r

theorem weight_continuous (hc : 0 < c) : Continuous (weight c) :=
  (continuous_id.pow 2).div
    (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
    (fun x => (scale_pos hc x).ne')

theorem gap_rate (hc : 0 < c) (u : ℝ) :
    HasDerivAt (gap c) (-(2*c*u*(1+u^3))/(3*(Radial.scale c u)^2)) u := by
  have hw := weight_continuous hc
  have hd := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable (-1) u)
    hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hs := scale_pos hc u
  refine (((((hasDerivAt_id' u).pow 3).const_add 1).div
    ((gas_scale_rate c u).const_mul 3) (by positivity)).sub hd).congr_deriv ?_
  unfold weight
  norm_num
  field_simp
  ring

theorem gap_moment (hc : 0 < c) (u : ℝ) :
    gap c u = c / Radial.scale c u * moment c u := by
  have hs := scale_pos hc u
  have q : Continuous (fun r : ℝ => r^2/Radial.scale c u) := by fun_prop
  have h : (∫ r in (-1:ℝ)..u, r^2/Radial.scale c u) = (1+u^3)/(3*Radial.scale c u) := by
    have hd (t : ℝ) (_ : t ∈ uIcc (-1:ℝ) u) :
        HasDerivAt (fun r => r^3/(3*Radial.scale c u)) (t^2/Radial.scale c u) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const (3*Radial.scale c u)).congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (q.intervalIntegrable _ _)]
    ring
  rw [gap,← h,← intervalIntegral.integral_sub (q.intervalIntegrable _ _)
    ((weight_continuous hc).intervalIntegrable _ _),moment,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  have hr := scale_pos hc r
  unfold kernel weight
  unfold Radial.scale at hs hr ⊢
  field_simp
  ring

theorem gap_zero_pos (hc : 0 < c) : 0 < gap c 0 := by
  rw [gap_moment hc]
  have hs := scale_pos hc 0
  refine mul_pos (by positivity) ?_
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0:ℝ)) (g := kernel c 0) (show (-1:ℝ)<0 by norm_num)
    continuousOn_const (kernel_continuous hc.le 0).continuousOn
    (by intro x _; norm_num [kernel]; positivity)
    ⟨-1,by norm_num,by norm_num [kernel]; positivity⟩
  simpa [moment] using h

theorem gap_one_neg (hc : 0 < c) : gap c 1 < 0 := by
  rw [gap_moment hc]
  have hs := scale_pos hc 1
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => (0:ℝ)) (f := kernel c 1) (show (-1:ℝ)<1 by norm_num)
    (kernel_continuous hc.le 1).continuousOn continuousOn_const
    (by
      intro x hx
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by
        nlinarith [hx.1,hx.2])) (sq_nonneg _))
    ⟨1/2,by norm_num,by
      apply div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  simpa [moment] using h

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.weight_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_moment
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_zero_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_one_neg
