import PressureWorkMediant

/-! The unknown target is used in the proof only. Its two positive integer weights follow subtraction at each rejected trial. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

variable {s : Box} (hs : Ordered s) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
include hs

theorem middle_weight :
    (s.a+s.d)*middle s=s.a*s.lo+s.d*s.hi :=
  mul_div_cancel₀ _ (add_pos hs.2.2.2.1 hs.2.2.2.2).ne'

theorem location_above (h : n < m) :
    located (above s) n (m-n)=located s n m := by
  simp only [located,above,Nat.cast_sub h.le]
  apply congrArg₂ (fun x y : ℝ => x/y)
  · linarith only [congrArg (fun x => (n:ℝ)*x) (middle_weight hs)]
  ring

theorem location_below (h : m < n) :
    located (below s) (n-m) m=located s n m := by
  simp only [located,below,Nat.cast_sub h.le]
  apply congrArg₂ (fun x y : ℝ => x/y)
  · linarith only [congrArg (fun x => (m:ℝ)*x) (middle_weight hs)]
  ring

include hn hm

theorem middle_offset :
    (located s n m-middle s)*((n:ℝ)*s.a+(m:ℝ)*s.d)=
      ((m:ℝ)-(n:ℝ))*(s.d*(s.hi-middle s)) := by
  have hp := add_pos (mul_pos (Nat.cast_pos.mpr hn) hs.2.2.2.1)
    (mul_pos (Nat.cast_pos.mpr hm) hs.2.2.2.2)
  rw [sub_mul,located,div_mul_cancel₀ _ hp.ne']
  linarith only [congrArg (fun x => (n:ℝ)*x) (middle_weight hs)]

theorem weight_order :
    (middle s < located s n m → n < m) ∧ (located s n m < middle s → m < n) := by
  have hp := add_pos (mul_pos (Nat.cast_pos.mpr hn) hs.2.2.2.1)
    (mul_pos (Nat.cast_pos.mpr hm) hs.2.2.2.2)
  have hd := mul_pos hs.2.2.2.2 (sub_pos.mpr (middle_inside hs).2)
  constructor
  · intro h
    have hx := mul_pos (sub_pos.mpr h) hp
    rw [middle_offset hs hn hm] at hx
    exact Nat.cast_lt.mp (sub_pos.mp (pos_of_mul_pos_left hx hd.le))
  intro h
  have hx := mul_neg_of_neg_of_pos (sub_neg.mpr h) hp
  rw [middle_offset hs hn hm] at hx
  exact Nat.cast_lt.mp (sub_neg.mp (neg_of_mul_neg_left hx hd.le))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.middle_weight
#print axioms Kasumi.PressureWork.location_above
#print axioms Kasumi.PressureWork.location_below
#print axioms Kasumi.PressureWork.middle_offset
#print axioms Kasumi.PressureWork.weight_order
