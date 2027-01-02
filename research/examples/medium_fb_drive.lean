import medium_fb_model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Piecewise

/-! A finite pressure pulse. Both the value and the slope vanish where
the sinusoidal profile joins the constant exterior. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set

def pulse (t : ℝ) := if t ∈ Icc (0:ℝ) 1 then Real.sin (Real.pi*t)^2 else 0

def pulseSlope (t : ℝ) := 2 * Real.sin (Real.pi*t) * (Real.cos (Real.pi*t) * Real.pi)

theorem pulse_derivative (t : ℝ) :
    HasDerivAt pulse (if t ∈ Icc (0:ℝ) 1 then pulseSlope t else 0) t := by
  have hc := hasDerivAt_const t (0:ℝ)
  split_ifs with ht
  · have hd : HasDerivAt (fun x : ℝ => Real.sin (Real.pi*x)^2) (pulseSlope t) t := by
      simpa [pulseSlope] using (((hasDerivAt_id' t).const_mul Real.pi).sin.pow 2)
    have hi : HasDerivWithinAt pulse (pulseSlope t) (Icc 0 1) t :=
      hd.hasDerivWithinAt.congr_of_mem (fun _ hx => if_pos hx) ht
    by_cases h : t ∈ Ioo (0:ℝ) 1
    · exact hi.hasDerivAt (Icc_mem_nhds h.1 h.2)
    have he : t ∈ Icc (0:ℝ) 1 \ Ioo 0 1 := ⟨ht,h⟩
    rw [Icc_diff_Ioo_same zero_le_one,mem_insert_iff,mem_singleton_iff] at he
    have hz : pulse t = 0 ∧ pulseSlope t = 0 := by
      rcases he with rfl | rfl <;> simp [pulse,pulseSlope]
    have ho : HasDerivWithinAt pulse 0 (Icc 0 1)ᶜ t :=
      hc.hasDerivWithinAt.congr (fun _ hx => if_neg hx) hz.1
    rw [hz.2] at hi ⊢
    exact (hi.union ho).hasDerivAt (by simp)
  · apply hc.congr_of_eventuallyEq
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with x hx
    exact if_neg hx

theorem pulse_smooth : ContDiff ℝ 1 pulse := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (pulse_derivative t).differentiableAt,?_⟩
  rw [deriv_eq pulse_derivative]
  have hc : Continuous pulseSlope := by unfold pulseSlope; fun_prop
  refine Continuous.piecewise (s := Icc (0:ℝ) 1) ?_ hc continuous_const
  intro t ht
  rw [frontier_Icc zero_le_one,mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl | rfl <;> simp [pulseSlope]

theorem pulse_range (t : ℝ) : pulse t ∈ Icc (0:ℝ) 1 := by
  unfold pulse
  split
  · exact ⟨sq_nonneg _,Real.sin_sq_le_one _⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem pulse_initial : pulse 0 = 0 := by simp [pulse]

theorem pulse_peak : pulse (1/2) = 1 := by
  rw [pulse,if_pos (by norm_num : (1:ℝ)/2 ∈ Icc 0 1),mul_one_div,Real.sin_pi_div_two,one_pow]

theorem pulse_up {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : 0 ≤ deriv pulse t := by
  have hp := Real.pi_pos.le
  have hu : t ≤ 1 := ht.2.trans (by norm_num)
  have h₁ := mul_nonneg hp ht.1
  have h₂ : Real.pi*t ≤ Real.pi/2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht.2 hp
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h₁ (by linarith)
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h₂
  rw [(pulse_derivative t).deriv,if_pos (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,hu⟩),pulseSlope]
  exact mul_nonneg (mul_nonneg (by norm_num) hs) (mul_nonneg hc hp)

theorem pulse_down {t : ℝ} (ht : 1/2 ≤ t) : deriv pulse t ≤ 0 := by
  rw [(pulse_derivative t).deriv]
  split_ifs with h
  · have hp := Real.pi_pos.le
    have h₁ : Real.pi/2 ≤ Real.pi*t := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht hp
    have h₂ : Real.pi*t ≤ Real.pi := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h.2 hp
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp h.1) h₂
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le h₁ (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hs)
      (mul_nonpos_of_nonpos_of_nonneg hc hp)
  · exact le_rfl

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_derivative
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_smooth
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_range
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_initial
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_peak
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_up
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_down
