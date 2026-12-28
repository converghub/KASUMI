import LargeLowerArithmetic

/-! The stored entries are shifted by Q. All checks are exact natural-number equations. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Cert
variable {h w P Q S U D J : ℕ} {R T c d : ℝ} {a b : Grid}

def shape (h w Q J : ℕ) (a b : Grid) := every (fun y => every (fun x =>
  (a y ((w+1-x)%w) + a y x == 2*Q) &&
  (b ((h+1-y)%h) x + b y x == 2*Q) &&
  (a y ((x+1)%w) + b ((y+1)%h) x + J == a y x + b y x + (if y==0 && x==0 then Q else 0))) w) h

theorem shape_at (he : shape h w Q J a b = true) (y : Fin h) (x : Fin w) :
    a y.val ((w+1-x.val)%w) + a y.val x.val = 2*Q ∧
    b ((h+1-y.val)%h) x.val + b y.val x.val = 2*Q ∧
    a y.val ((x.val+1)%w) + b ((y.val+1)%h) x.val + J =
      a y.val x.val + b y.val x.val + (if y.val=0 ∧ x.val=0 then Q else 0) := by
  have ht := test (test he y.val y.isLt) x.val x.isLt
  simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using ht

variable [NeZero h] [NeZero w]

theorem flip_val (x : Fin w) : (1-x).val = (w+1-x.val)%w := by
  have hx : (w : Fin w) = 0 := by ext; simp
  rw [← Fin.val_natCast, Nat.cast_sub (show x.val ≤ w+1 by omega), Nat.cast_add, hx,
    zero_add,Nat.cast_one,Fin.cast_val_eq_self]

theorem next_val (x : Fin w) : (x+1).val = (x.val+1)%w := by
  rw [← Fin.val_natCast,Nat.cast_add,Fin.cast_val_eq_self,Nat.cast_one]

omit [NeZero h] in
theorem oddH (he : shape h w Q J a b = true) (y : Fin h) (x : Fin w) :
    value Q a (y,1-x) = -value Q a (y,x) := by
  have ht : (a y.val ((w+1-x.val)%w):ℝ)+a y.val x.val = 2*Q := by
    exact_mod_cast (shape_at he y x).1
  simp only [value,flip_val]
  rw [← neg_div]
  congr 1
  linarith only [ht]

omit [NeZero w] in
theorem oddV (he : shape h w Q J a b = true) (y : Fin h) (x : Fin w) :
    value Q b (1-y,x) = -value Q b (y,x) := by
  have ht : (b ((h+1-y.val)%h) x.val:ℝ)+b y.val x.val = 2*Q := by
    exact_mod_cast (shape_at he y x).2.1
  simp only [value,flip_val]
  rw [← neg_div]
  congr 1
  linarith only [ht]

theorem source (he : shape h w Q J a b = true) (hj : h*w*J = Q) (hq : 0<Q)
    (y : Fin h) (x : Fin w) :
    value Q a (y,x+1)-value Q a (y,x) + (value Q b (y+1,x)-value Q b (y,x)) =
      (if (y,x) = 0 then 1 else 0) - 1/(h*w:ℝ) := by
  have ht := (shape_at he y x).2.2
  have hl : (y,x) = (0 : Label h w) ↔ y.val=0 ∧ x.val=0 := by
    simp only [Prod.mk_eq_zero,Fin.ext_iff,Fin.val_zero]
  have hj' : (h:ℝ)*w*J = Q := by exact_mod_cast hj
  have hn : (0:ℝ) < Q := Nat.cast_pos.mpr hq
  have hu : (h:ℝ)*w ≠ 0 := by intro h; rw [h,zero_mul] at hj'; linarith only [hn,hj']
  have hs : 1/(h*w:ℝ) = (J:ℝ)/Q := (div_eq_div_iff hu hn.ne').mpr (by
    rw [one_mul,mul_comm (J:ℝ),hj'])
  simp only [value,next_val,hl,hs]
  have hw := congrArg (Nat.cast (R:=ℝ)) ht
  push_cast at hw
  by_cases hz : y.val=0 ∧ x.val=0
  · rw [if_pos hz] at hw ⊢
    field_simp
    linarith only [hw]
  rw [if_neg hz] at hw ⊢
  field_simp
  linarith only [hw]

end Cert

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Cert.source
#print axioms Kasumi.Grid.Large.Cert.oddH
