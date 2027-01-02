import medium_rv_moment
import medium_rv_range

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Set Filter
open scoped Topology NNReal


open Radial

variable {c u : ℝ}

theorem gap_continuous (hc : 0 < c) : Continuous (gap c) :=
  continuous_iff_continuousAt.mpr fun u => (gap_rate hc u).continuousAt

theorem gap_rise (hc : 0 < c) : StrictMonoOn (gap c) (Icc (-1:ℝ) 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (gap_continuous hc).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(gap_rate hc x).deriv]
  have hs : 0 < 1+x^3 := by
    have h : 0 < x^2-x+1 := by nlinarith [hx.2]
    nlinarith [mul_pos (show 0 < 1+x by linarith [hx.1]) h]
  have := scale_pos hc x
  apply div_pos _ (by positivity)
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hx.2) hs)

theorem gap_fall (hc : 0 < c) : StrictAntiOn (gap c) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (gap_continuous hc).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx' : 0 < x := hx
  have := scale_pos hc x
  rw [(gap_rate hc x).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

theorem gap_root (hc : 0 < c) : ∃ u ∈ Ioo (0:ℝ) 1, gap c u = 0 := by
  have h := gap_zero_pos hc
  have h' := gap_one_neg hc
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' zero_le_one
    (gap_continuous hc).continuousOn (show (0:ℝ) ∈ Icc (gap c 1) (gap c 0) from ⟨h'.le,h.le⟩)
  exact ⟨u,⟨hu.1.lt_of_ne (by rintro rfl; exact h.ne he.symm),
    hu.2.lt_of_ne (by rintro rfl; exact h'.ne he)⟩,he⟩

def delay (c : ℝ) : ℝ := if hc : 0 < c then (gap_root hc).choose else 0

theorem delay_spec (hc : 0 < c) : delay c ∈ Ioo (0:ℝ) 1 ∧ gap c (delay c) = 0 := by
  rw [delay,dif_pos hc]
  exact (gap_root hc).choose_spec

theorem gap_iff (hc : 0 < c) (u : ℝ) : gap c u = 0 ↔ moment c u = 0 := by
  rw [gap_moment hc, mul_eq_zero]
  exact or_iff_right (div_ne_zero hc.ne' (scale_pos hc u).ne')

theorem delay_eq (hc : 0 < c) (hu : 0 < u) : delay c = u ↔ moment c u = 0 := by
  rw [← gap_iff hc]
  exact ⟨fun h => h ▸ (delay_spec hc).2,fun h =>
    (gap_fall hc).injOn (delay_spec hc).1.1.le hu.le ((delay_spec hc).2.trans h.symm)⟩

theorem delay_range (hc : 0 < c) : 1/2 < delay c ∧ 0 < 3-5*(delay c)^2-2*(delay c)^5 :=
  moment_zero_range hc (delay_spec hc).1.1 ((gap_iff hc _).mp (delay_spec hc).2)

theorem delay_inverse (hl : 1/2 < u) (hr : 0 < 3-5*u^2-2*u^5) :
    ∃! c : ℝ, 0 < c ∧ delay c = u := by
  have hp : 0 < u := by linarith
  obtain ⟨c,⟨hc,h⟩,hu⟩ := existsUnique_moment_zero hl hr
  exact ⟨c,⟨hc,(delay_eq hc hp).mpr h⟩,fun d hd => hu d ⟨hd.1,(delay_eq hd.1 hp).mp hd.2⟩⟩

theorem delay_fall : StrictAntiOn delay (Ioi (0:ℝ)) := by
  intro c hc d hd hcd
  change 0 < c at hc
  change 0 < d at hd
  obtain ⟨⟨hp,_⟩,hz⟩ := delay_spec hc
  have he := normalized_strictAntiOn hp hc.le hd.le hcd
  have he0 := (normalized_eq_zero_iff hc.le _).mpr ((gap_iff hc _).mp hz)
  change normalized d (delay c) < normalized c (delay c) at he
  rw [he0] at he
  have hm := neg_of_mul_neg_right he (show 0 ≤ 1+d*(delay c)^2 by positivity)
  have hn : gap d (delay c) < 0 := by
    rw [gap_moment hd]
    exact mul_neg_of_pos_of_neg (div_pos hd (scale_pos hd _)) hm
  by_contra! hb
  have hs := (gap_fall hd).antitoneOn hp.le (delay_spec hd).1.1.le hb
  rw [(delay_spec hd).2] at hs
  exact not_le_of_gt hn hs

theorem gap_signs (hc : 0 < c) (hu : -1 < u) :
    (0 < gap c u ↔ u < delay c) ∧ (gap c u = 0 ↔ u = delay c) ∧
      (gap c u < 0 ↔ delay c < u) := by
  obtain ⟨⟨hp,_⟩,he⟩ := delay_spec hc
  rcases le_or_gt u 0 with h | h
  · have ha := gap_rise hc (left_mem_Icc.mpr (by norm_num)) ⟨hu.le,h⟩ hu
    have hi : gap c (-1) = 0 := by norm_num [gap]
    rw [hi] at ha
    have hlt := h.trans_lt hp
    simp [ha,ha.ne',not_lt_of_ge ha.le,hlt,hlt.ne,not_lt_of_ge hlt.le]
  have hf := gap_fall hc
  exact ⟨by rw [← he]; exact ⟨fun q => lt_of_not_ge fun k =>
    not_le_of_gt q (hf.antitoneOn hp.le h.le k),hf h.le hp.le⟩,
    (gap_iff hc u).trans ((delay_eq hc h).symm.trans eq_comm),
    by rw [← he]; exact ⟨fun q => lt_of_not_ge fun k =>
    not_le_of_gt q (hf.antitoneOn h.le hp.le k),hf hp.le h.le⟩⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_rise
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_fall
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_root
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.delay_spec
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_iff
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.delay_eq
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.delay_range
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.delay_inverse
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.delay_fall
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.gap_signs
