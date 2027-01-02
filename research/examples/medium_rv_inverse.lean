import medium_rv_clock
import medium_rv_separation
import medium_rv_number

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Set Filter
open scoped Topology NNReal


variable {c d u v : ℝ}

theorem moment_spread (hc : 0 < c) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (1+c*u^2)*(moment c u - moment c v) ≤ 4*(v-u) := by
  have h₁ : -1 ≤ v := by linarith
  have h₂ := hu.trans huv
  have hf := kernel_continuous hc.le u
  have hg := kernel_continuous hc.le v
  have htail : 0 ≤ ∫ r in u..v, kernel c u r := by
    refine intervalIntegral.integral_nonneg huv ?_
    intro r hr
    have h : 0 ≤ r^2-u^2 := by nlinarith [hr.1]
    unfold kernel
    positivity
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.intervalIntegrable (-1) u) (hf.intervalIntegrable u v)
  have hm : moment c u ≤ ∫ r in (-1:ℝ)..v, kernel c u r :=
    by rw [← he]; exact le_add_of_nonneg_right htail
  have hi : (∫ r in (-1:ℝ)..v, kernel c u r) ≤
      ∫ r in (-1:ℝ)..v, ((v^2-u^2)/(1+c*u^2) + kernel c v r) := by
    refine intervalIntegral.integral_mono_on h₁ (hf.intervalIntegrable _ _)
      ((continuous_const.add hg).intervalIntegrable _ _) ?_
    intro r hr
    rw [← sub_le_iff_le_add]
    have hh : r^2 ≤ 1 := by nlinarith [hr.1,hr.2.trans hv]
    have hu' : u^2 ≤ 1 := by nlinarith [huv.trans hv]
    have hb := mul_le_mul_of_nonneg_left hu' (sq_nonneg r)
    have hz : (1+c*u^2)*r^2 ≤ 1+c*r^2 := by nlinarith [mul_le_mul_of_nonneg_left hb hc.le]
    have hk := mul_le_mul_of_nonneg_left hz (show 0 ≤ v^2-u^2 by nlinarith)
    unfold kernel
    rw [← sub_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show ((r^2-u^2)*r^2-(r^2-v^2)*r^2)*(1+c*u^2) ≤
        (v^2-u^2)*(1+c*r^2) by convert hk using 1; ring]
  rw [intervalIntegral.integral_add (intervalIntegrable_const) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul] at hi
  have q := sub_le_iff_le_add.mpr (hm.trans hi)
  have hd : 0 < 1+c*u^2 := by positivity
  refine (mul_le_mul_of_nonneg_left q hd.le).trans ?_
  have hvu : (v+1)*(v+u) ≤ 4 := by
    have H := mul_le_mul (show v+1 ≤ 2 by linarith) (show v+u ≤ 2 by linarith)
      (by positivity) (by norm_num)
    linarith only [H]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hvu (sub_nonneg.mpr huv)]

theorem inverse_ordered (hc : 0 < c) (hcd : c ≤ d) :
    d/(1+d)-c/(1+c) ≤ 175*(delay c - delay d) := by
  have hd := hc.trans_le hcd
  obtain ⟨⟨hu, _⟩,he⟩ := delay_spec hd
  obtain ⟨⟨_,hv⟩,hf⟩ := delay_spec hc
  have h := normalized_separation hc hcd (show delay d ∈ Icc (0:ℝ) 1 from
    ⟨hu.le,(delay_spec hd).1.2.le⟩)
  have h' := moment_spread hc hu.le (delay_fall.antitoneOn hc hd hcd) hv.le
  rw [(normalized_eq_zero_iff hd.le _).mpr ((gap_iff hd _).mp he),sub_zero,normalized] at h
  rw [(gap_iff hc _).mp hf,sub_zero] at h'
  linarith only [h,h']

/-- Global error control for the fractional volume reduction. The
unbounded scale c itself is not the observable bounded by this theorem. -/
theorem inverse_stability (hc : 0 < c) (hd : 0 < d) :
    |c/(1+c)-d/(1+d)| ≤ 175*|delay c - delay d| := by
  have hs {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      |a/(1+a)-b/(1+b)| ≤ 175*|delay a - delay b| := by
    have hb := ha.trans_le hab
    have he : a/(1+a) ≤ b/(1+b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he),
      abs_of_nonneg (sub_nonneg.mpr (delay_fall.antitoneOn ha hb hab))]
    exact inverse_ordered ha hab
  rcases le_total c d with h | h
  · exact hs hc h
  · rw [abs_sub_comm,abs_sub_comm (delay c)]
    exact hs hd h

theorem observation_error (hc : 0 < c) (hd : 0 < d) {τ ε δ : ℝ}
    (h₁ : |(1 + delay c) - τ| ≤ ε) (h₂ : |(1 + delay d) - τ| ≤ δ) :
    |c/(1+c)-d/(1+d)| ≤ 175*(ε+δ) := by
  refine (inverse_stability hc hd).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem time_bracket : 1.68780724030480 < 1 + delay 1 ∧ 1 + delay 1 < 1.68780724030481 := by
  have hl := (gap_signs one_pos (show (-1:ℝ) < lowerTime by norm_num [lowerTime])).1.mp number_left
  have hr := (gap_signs one_pos (show (-1:ℝ) < upperTime by norm_num [upperTime])).2.2.mp number_right
  unfold lowerTime at hl
  unfold upperTime at hr
  constructor <;> linarith

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.moment_spread
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.inverse_ordered
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.inverse_stability
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.observation_error
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.time_bracket
