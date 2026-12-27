import PressureWorkHorizontal

/-! An interval carries positive weights. Starting from 0/1 and 1/1, its weighted middle is the rational mediant. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

structure Box where
  lo : ℝ
  hi : ℝ
  a : ℝ
  d : ℝ

def Ordered (s : Box) := 0 ≤ s.lo ∧ s.lo < s.hi ∧ s.hi ≤ 1 ∧ 0 < s.a ∧ 0 < s.d

def firstBox : Box := ⟨0,1,1,1⟩
def middle (s : Box) := (s.a*s.lo+s.d*s.hi)/(s.a+s.d)
def above (s : Box) : Box := ⟨middle s,s.hi,s.a+s.d,s.d⟩
def below (s : Box) : Box := ⟨s.lo,middle s,s.a,s.a+s.d⟩
def located (s : Box) (n m : ℕ) :=
  ((n:ℝ)*s.a*s.lo+(m:ℝ)*s.d*s.hi)/((n:ℝ)*s.a+(m:ℝ)*s.d)

theorem first_ordered : Ordered firstBox := by norm_num [Ordered,firstBox]

theorem first_located (n m : ℕ) :
    located firstBox n m=(m:ℝ)/(n+m:ℝ) := by simp [located,firstBox]

variable {s : Box} (hs : Ordered s)
include hs

theorem middle_inside : s.lo < middle s ∧ middle s < s.hi := by
  obtain ⟨_,h,_,ha,hd⟩ := hs
  have hp := add_pos ha hd
  rw [middle,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · linarith only [mul_lt_mul_of_pos_left h hd]
  linarith only [mul_lt_mul_of_pos_left h ha]

theorem middle_interior : 0 < middle s ∧ middle s < 1 :=
  ⟨hs.1.trans_lt (middle_inside hs).1,(middle_inside hs).2.trans_le hs.2.2.1⟩

theorem above_ordered : Ordered (above s) :=
  ⟨(middle_interior hs).1.le,(middle_inside hs).2,hs.2.2.1,
    add_pos hs.2.2.2.1 hs.2.2.2.2,hs.2.2.2.2⟩

theorem below_ordered : Ordered (below s) :=
  ⟨hs.1,(middle_inside hs).1,(middle_interior hs).2.le,hs.2.2.2.1,
    add_pos hs.2.2.2.1 hs.2.2.2.2⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.first_ordered
#print axioms Kasumi.PressureWork.first_located
#print axioms Kasumi.PressureWork.middle_inside
#print axioms Kasumi.PressureWork.middle_interior
#print axioms Kasumi.PressureWork.above_ordered
#print axioms Kasumi.PressureWork.below_ordered
