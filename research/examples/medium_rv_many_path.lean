import medium_rv_many_base

/-! Quadratic specific volume with a prescribed turn time. For g = q = 1
the first law gives (v e)' = v, so each summand has a positive energy path. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Set

def turnVolume (s t : ℝ) := 1 + (t - s)^2

def turnEnergy (s t : ℝ) := (1 + t + ((t - s)^3 + s^3)/3) / (1 + (t - s)^2)

theorem turn_energy_pos {s t : ℝ} (ht : 0 ≤ t) : 0 < turnEnergy s t := by
  unfold turnEnergy
  rw [show (t - s)^3 + s^3 = t * (3 * (s - t/2)^2 + t^2/4) by ring]
  positivity

theorem turn_cycle {s T : ℝ} (hs : 0 < s) (hT : 2*s ≤ T) :
    Cycle s T 1 (turnVolume s) (fun t => 2*(t-s)) (turnEnergy s) (fun _ => 1) := by
  have hv (t : ℝ) : 0 < turnVolume s t := by unfold turnVolume; positivity
  have hd (t : ℝ) : HasDerivAt (turnVolume s) (2*(t-s)) t := by
    refine ((((hasDerivAt_id' t).sub_const s).pow 2).const_add 1).congr_deriv ?_
    norm_num
  refine ⟨⟨by linarith, fun t _ => hv t, fun t _ => hd t, ?_, continuousOn_const⟩,
    hs, by linarith, one_pos, ?_, ?_, ?_, fun _ _ => zero_le_one, fun _ _ => one_pos⟩
  · intro t _
    have hn : HasDerivAt (fun r => 1 + r + ((r - s)^3 + s^3)/3) (turnVolume s t) t := by
      have hr := hasDerivAt_id' t
      refine ((hr.const_add 1).add
        ((((hr.sub_const s).pow 3).add_const (s^3)).div_const 3)).congr_deriv ?_
      norm_num [turnVolume]
    refine (hn.div (hd t) (hv t).ne').congr_deriv ?_
    have hp := (hv t).ne'
    change _ = 1 - 1 * ((1 + t + ((t - s)^3 + s^3)/3) / turnVolume s t) *
      (2*(t-s)) / turnVolume s t
    field_simp
    ring
  · exact fun t ht => mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr ht.2)
  · exact fun t ht => mul_pos (by norm_num) (sub_pos.mpr ht.1)
  · unfold turnVolume
    nlinarith [mul_nonneg (show 0 ≤ T by linarith) (sub_nonneg.mpr hT)]

theorem turn_bias (s : ℝ) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    bias T 1 (turnVolume s) (turnEnergy s) (fun _ => 1) t = part s t := by
  rw [bias_eq ht, HeatPath.excess, Real.rpow_one, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_one]
  unfold turnVolume turnEnergy part
  have h0 : 0 < 1 + (0 - s)^2 := by positivity
  have ht' : 0 < 1 + (t - s)^2 := by positivity
  field_simp
  ring

theorem blend_physical (l : List ℝ) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    (l.map (fun s => bias T 1 (turnVolume s) (turnEnergy s) (fun _ => 1) t)).sum =
      blend l t := by
  simp_rw [turn_bias _ ht, blend]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.turn_energy_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.turn_cycle
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.turn_bias
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.blend_physical
