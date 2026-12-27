import PressureWorkWeights

/-! A rational interior target of denominator D is reached, or another zero slope is found, within D-1 evaluations. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

def march (d : ℝ → ℝ) : ℕ → Box → ℝ
  | 0,s => middle s
  | n+1,s =>
    if d (middle s) = 0 then middle s
    else if 0 < d (middle s) then march d n (above s) else march d n (below s)

def Directs (d : ℝ → ℝ) (b : ℝ) :=
  ∀ t : ℝ, 0 < t → t < 1 → (0 < d t → t < b) ∧ (d t < 0 → b < t)

variable {d : ℝ → ℝ} {b : ℝ} (hd : Directs d b)

theorem march_inside (d : ℝ → ℝ) (j : ℕ) {s : Box} (hs : Ordered s) :
    0 < march d j s ∧ march d j s < 1 := by
  induction j generalizing s with
  | zero => exact middle_interior hs
  | succ j ih =>
    rw [march]
    split_ifs
    · exact middle_interior hs
    · exact ih (above_ordered hs)
    exact ih (below_ordered hs)

include hd in
theorem found_zero (j : ℕ) {s : Box} (hs : Ordered s) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) (hl : n+m ≤ j+2) (hb : located s n m=b) :
    d (march d j s)=0 := by
  induction j generalizing s n m with
  | zero =>
    rw [march]
    have hx := middle_interior hs
    obtain ⟨hp,hq⟩ := hd (middle s) hx.1 hx.2
    rw [←hb] at hp hq
    obtain ⟨ha,hc⟩ := weight_order hs hn hm
    rcases lt_trichotomy (d (middle s)) 0 with h|h|h
    · have := hc (hq h)
      omega
    · exact h
    have := ha (hp h)
    omega
  | succ j ih =>
    have hx := middle_interior hs
    obtain ⟨hp,hq⟩ := hd (middle s) hx.1 hx.2
    rw [←hb] at hp hq
    obtain ⟨ha,hc⟩ := weight_order hs hn hm
    rw [march]
    split_ifs with hz ht
    · exact hz
    · have hm' := ha (hp ht)
      exact ih (above_ordered hs) hn (Nat.sub_pos_of_lt hm') (by omega)
        ((location_above hs hm').trans hb)
    have hn' := hc (hq (lt_of_le_of_ne (le_of_not_gt ht) hz))
    exact ih (below_ordered hs) (Nat.sub_pos_of_lt hn') hm (by omega)
      ((location_below hs hn').trans hb)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.march_inside
#print axioms Kasumi.PressureWork.found_zero
