import PressureExactSearch
import PressureWorkHorizontal

/-! A dyadic search window contains a maximum and has the exact declared width. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork

structure Contains (x : ℝ) (w : Window) : Prop where
  low : 0 ≤ w.low
  high : w.high ≤ 1
  left : (w.low:ℝ) ≤ x
  right : x ≤ w.high
  size : w.high-w.low=1/(2:ℚ)^w.depth

variable {x : ℝ} {w : Window} (h : Contains x w)

theorem start_window (hx : x ∈ Domain) : Contains x initial :=
  ⟨le_rfl,le_rfl,by simpa [initial] using hx.1,by simpa [initial] using hx.2,
    by simp [initial]⟩

include h

theorem window_order : w.low < w.high := by
  apply sub_pos.mp
  rw [h.size]
  positivity

theorem center_bounds : w.low < center w ∧ center w < w.high := by
  unfold center
  constructor <;> linarith only [window_order h]

theorem center_interior : (0:ℝ)<center w ∧ (center w:ℝ)<1 := by
  obtain ⟨ha,hb⟩ := center_bounds h
  exact ⟨by exact_mod_cast h.low.trans_lt ha,by exact_mod_cast hb.trans_le h.high⟩

theorem admissible {t : ℚ} (ht : t ∈ Set.Icc w.low w.high) : (t:ℝ) ∈ Domain :=
  ⟨by exact_mod_cast h.low.trans ht.1,by exact_mod_cast ht.2.trans h.high⟩

theorem center_inside : center w ∈ Set.Icc w.low w.high :=
  ⟨(center_bounds h).1.le,(center_bounds h).2.le⟩

theorem proposed_inside : proposed w ∈ Set.Icc w.low w.high :=
  recover_inside _ h.low (window_order h).le h.high

theorem halved (d : ℚ) (hl : 0 < d → (center w:ℝ) ≤ x)
    (hr : d ≤ 0 → x ≤ center w) : Contains x (branch w d) := by
  have hp : 1/(2:ℚ)^(w.depth+1)=(w.high-w.low)/2 := by
    rw [h.size,pow_succ,div_mul_eq_div_div]
  unfold branch
  split
  · rename_i hd
    refine ⟨h.low.trans (center_inside h).1,h.high,hl hd,h.right,?_⟩
    dsimp only
    rw [hp,center]
    ring
  rename_i hd
  refine ⟨h.low,(center_inside h).2.trans h.high,h.left,hr (le_of_not_gt hd),?_⟩
  dsimp only
  rw [hp,center]
  ring

theorem unique_candidate {p d : ℕ} (hd : 0 < d) (hx : x = (p:ℝ)/d)
    (hh : (p+d)^2 < 2^w.depth) : (proposed w:ℝ) = x := by
  have hl := h.left
  have hr := h.right
  have hq : (((p:ℚ)/d:ℚ):ℝ)=(p:ℝ)/d := by push_cast; rfl
  rw [hx,←hq] at hl hr ⊢
  have he := recover_exact h.low h.high hd (p:=p) (by exact_mod_cast hl)
    (by exact_mod_cast hr) hh h.size.le
  unfold proposed
  exact_mod_cast he

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.start_window
#print axioms Kasumi.PressureExact.window_order
#print axioms Kasumi.PressureExact.center_bounds
#print axioms Kasumi.PressureExact.center_interior
#print axioms Kasumi.PressureExact.admissible
#print axioms Kasumi.PressureExact.center_inside
#print axioms Kasumi.PressureExact.proposed_inside
#print axioms Kasumi.PressureExact.halved
#print axioms Kasumi.PressureExact.unique_candidate
