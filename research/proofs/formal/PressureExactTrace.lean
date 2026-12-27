import PressureExactFast

/-! Recover the final window invariant and infer the supporting-line sign at an interior bracket boundary. No trace needs to be transmitted. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork

structure Located (o : Reader) (x : ℝ) (r : Report) : Prop where
  held : Contains x r.window
  test : r.atParam ∈ Set.Icc r.window.low r.window.high
  value : r.sample=o r.atParam

variable {F : ℝ → ℝ} {o : Reader} {M x : ℝ} {w : Window} {q : ℚ}
    (hc : Calibrated F o M) (hx : x ∈ Domain) (hp : PeakAt F x) (h : Contains x w)

include hc hx hp h

theorem locate_report (hstop : Eventual o q w) : Located o x (search o q w hstop) := by
  have h₀ : ∃ n, Within o q w n := hstop
  obtain ⟨n,hn⟩ := h₀
  induction n generalizing w with
  | zero =>
    rw [search]
    split
    · rename_i he
      rcases (accept_stage _ _ _ _ he).1 with rfl|rfl
      · exact ⟨h,center_inside h,rfl⟩
      exact ⟨h,proposed_inside h,rfl⟩
    rename_i z he
    exact (hn z he).elim
  | succ n ih =>
    rw [search]
    split
    · rename_i he
      rcases (accept_stage _ _ _ _ he).1 with rfl|rfl
      · exact ⟨h,center_inside h,rfl⟩
      exact ⟨h,proposed_inside h,rfl⟩
    rename_i z he
    exact ih (keep_peak hc hx hp h he).1 (tail_eventual hstop he) (hn z he)

theorem high_slope (hr : w.high < 1) : (o w.high).slope ≤ 0 := by
  have ht : (w.high:ℝ) ∈ Domain := admissible h ⟨(window_order h).le,le_rfl⟩
  have he : ((o w.high).slope:ℝ) ≤ 0 := by
    rcases h.right.eq_or_lt with hh|hh
    · have hr' : (w.high:ℝ) < 1 := by exact_mod_cast hr
      rw [hh] at hp
      exact nonpos_of_mul_nonpos_right
        (hc.peak _ ht hp 1 ⟨zero_le_one,le_rfl⟩) (sub_pos.mpr hr')
    have hs := (le_add_iff_nonneg_right _).mp ((hp _ ht).trans (hc.line _ ht _ hx))
    exact nonpos_of_mul_nonneg_right hs (sub_neg.mpr hh)
  exact_mod_cast he

theorem low_slope (hl : 0 < w.low) : 0 ≤ (o w.low).slope := by
  have ht : (w.low:ℝ) ∈ Domain := admissible h ⟨le_rfl,(window_order h).le⟩
  have he : (0:ℝ) ≤ (o w.low).slope := by
    rcases h.left.eq_or_lt with hh|hh
    · have hl' : (0:ℝ)<w.low := by exact_mod_cast hl
      rw [←hh] at hp
      exact nonneg_of_mul_nonpos_right
        (hc.peak _ ht hp 0 ⟨le_rfl,zero_le_one⟩) (sub_neg.mpr hl')
    have hs := (le_add_iff_nonneg_right _).mp ((hp _ ht).trans (hc.line _ ht _ hx))
    exact nonneg_of_mul_nonneg_right hs (sub_pos.mpr hh)
  exact_mod_cast he

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.locate_report
#print axioms Kasumi.PressureExact.high_slope
#print axioms Kasumi.PressureExact.low_slope
