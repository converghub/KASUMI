import PressureWorkQuadraticPath

/-! An affine support with quadratic interior error must be horizontal at an interior maximum. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

variable {b m c C : ℝ} {F : ℝ → ℝ}

def PeakAt (F : ℝ → ℝ) (b : ℝ) := ∀ t ∈ Domain, F t ≤ F b

theorem ascent_step (hc : 0 < c) (hC : 0 ≤ C) (hm : m ≠ 0) :
    ∃ h, 0 < h ∧ h ≤ c ∧ h^2*C < 2*c*(h*|m|) := by
  let h := min c (c*|m|/(C+1))
  have ha : 0 < |m| := abs_pos.mpr hm
  have hp : 0 < C+1 := by positivity
  have hh : 0 < h := lt_min hc (by positivity)
  have hz : h*(C+1) ≤ c*|m| := (le_div_iff₀ hp).mp (min_le_right ..)
  refine ⟨h,hh,min_le_left ..,?_⟩
  have hd : h*C < 2*c*|m| := by linarith only [hh,hz,mul_pos hc ha]
  linarith only [mul_lt_mul_of_pos_left hd hh]

theorem stationary_necessary (hb : 0 < b) (he : b < 1) (hC : 0 ≤ C)
    (hquad : ∀ t ∈ Domain, ∀ c : ℝ, 0 ≤ c → c ≤ 1-t → c ≤ t →
      2*c*(F b+(t-b)*m-F t) ≤ (t-b)^2*C)
    (hm : PeakAt F b) : m=0 := by
  by_contra h
  let c := min b (1-b)/2
  have hc : 0 < c := div_pos (lt_min hb (sub_pos.mpr he)) two_pos
  have hl : 2*c ≤ b := by unfold c; linarith only [min_le_left b (1-b)]
  have hr : 2*c ≤ 1-b := by unfold c; linarith only [min_le_right b (1-b)]
  obtain ⟨x,hx,hxc,ha⟩ := ascent_step hc hC h
  rcases lt_or_gt_of_ne h with hn|hp
  · have ht : b-x ∈ Domain := ⟨by linarith only [hl,hxc,hc],by linarith only [he,hx]⟩
    rw [abs_of_neg hn] at ha
    have hq := hquad (b-x) ht c hc.le (by linarith) (by linarith)
    linarith only [ha,hq,mul_le_mul_of_nonneg_left (hm (b-x) ht) hc.le]
  have ht : b+x ∈ Domain := ⟨by linarith only [hb,hx],by linarith only [hr,hxc,hc]⟩
  rw [abs_of_pos hp] at ha
  have hq := hquad (b+x) ht c hc.le (by linarith) (by linarith)
  linarith only [ha,hq,mul_le_mul_of_nonneg_left (hm (b+x) ht) hc.le]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.ascent_step
#print axioms Kasumi.PressureWork.stationary_necessary
