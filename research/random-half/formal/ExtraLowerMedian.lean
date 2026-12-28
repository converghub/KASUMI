import LargeLowerRisk
import LargeLowerTicks

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Multi
open Cert


/- A row has integer offset x from the smallest population and
   integer weight w per subset. The cost is in units of one offset. -/
structure Row where
  x : ℕ
  w : ℕ

abbrev Book := List Row

structure Totals where
  lo : ℕ
  hi : ℕ
  count : ℕ
  cost : ℕ

def join (a b : Totals) : Totals :=
  ⟨a.lo+b.lo, a.hi+b.hi, a.count+b.count, a.cost+b.cost⟩

def item (t : ℕ) (b : Row) : Totals :=
  ⟨if b.x<t then b.w else 0, if t<b.x then b.w else 0, b.w, b.w*delta b.x t⟩

def count (t : ℕ) : Book → Totals
  | [] => ⟨0,0,0,0⟩
  | b::s => join (item t b) (count t s)

def credit (r : Totals) : ℕ :=
  if 2*r.lo ≤ r.count ∧ 2*r.hi ≤ r.count then r.cost else 0

def total (f : Row → ℝ) : Book → ℝ
  | [] => 0
  | b::s => f b + total f s

def target (u : ℝ) (m x : ℕ) := u*((x:ℝ)-m)
def payment (u : ℝ) (m : ℕ) (z : ℝ) (b : Row) :=
  (b.w:ℝ)*|target u m b.x - z|

variable {u z : ℝ} {m t : ℕ} (hu : 0 ≤ u)

include hu in
theorem gap (m x t : ℕ) : |target u m x - target u m t| = u*(delta x t:ℝ) := by
  rw [target,target,← mul_sub,abs_mul,abs_of_nonneg hu,delta_cast]
  ring_nf

def drive (u : ℝ) (m t : ℕ) (z : ℝ) (r : Totals) :=
  u*r.cost + (r.count-2*(r.hi:ℝ))*(z-target u m t)

def retreat (u : ℝ) (m t : ℕ) (z : ℝ) (r : Totals) :=
  u*r.cost + (r.count-2*(r.lo:ℝ))*(target u m t-z)

include hu in
theorem drive_item (b : Row) (z : ℝ) :
    drive u m t z (item t b) ≤ payment u m z b := by
  have h := gap hu m b.x t
  have hw := Nat.cast_nonneg (α:=ℝ) b.w
  unfold drive payment
  simp only [item,Nat.cast_mul]
  rw [show u*((b.w:ℝ)*delta b.x t) = b.w*|target u m b.x-target u m t| by rw [h]; ring]
  split_ifs with h₁
  · have hs : target u m t ≤ target u m b.x :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr h₁.le) _) hu
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (target u m b.x-z)) hw]
  have hs : target u m b.x ≤ target u m t :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr (not_lt.mp h₁)) _) hu
  rw [abs_of_nonpos (sub_nonpos.mpr hs),Nat.cast_zero]
  linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (target u m b.x-z)) hw]

include hu in
theorem retreat_item (b : Row) (z : ℝ) :
    retreat u m t z (item t b) ≤ payment u m z b := by
  have h := gap hu m b.x t
  have hw := Nat.cast_nonneg (α:=ℝ) b.w
  unfold retreat payment
  simp only [item,Nat.cast_mul]
  rw [show u*((b.w:ℝ)*delta b.x t) = b.w*|target u m b.x-target u m t| by rw [h]; ring]
  split_ifs with h₁
  · have hs : target u m b.x ≤ target u m t :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr h₁.le) _) hu
    rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (target u m b.x-z)) hw]
  have hs : target u m t ≤ target u m b.x :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr (not_lt.mp h₁)) _) hu
  rw [abs_of_nonneg (sub_nonneg.mpr hs),Nat.cast_zero]
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self (target u m b.x-z)) hw]

include hu in
theorem costs (s : Book) :
    drive u m t z (count t s) ≤ total (payment u m z) s ∧
    retreat u m t z (count t s) ≤ total (payment u m z) s := by
  induction s with
  | nil => simp [drive,retreat,count,total]
  | cons b s ih =>
    rw [count,total]
    have p := drive_item (t:=t) (m:=m) hu b z
    have q := retreat_item (t:=t) (m:=m) hu b z
    simp only [drive,retreat,join,Nat.cast_add] at *
    constructor
    · linarith only [ih.1,p]
    linarith only [ih.2,q]

include hu in
theorem credit_le (m t : ℕ) (s : Book) (z : ℝ) :
    u*credit (count t s) ≤ total (payment u m z) s := by
  rw [credit]
  split_ifs with h
  · obtain ⟨hd,hr⟩ := costs (m:=m) (z:=z) (t:=t) hu s
    rcases le_total (target u m t) z with h1|h1
    · refine le_trans (le_add_of_nonneg_right (b:=(↑(count t s).count-2*((count t s).hi:ℝ))*
        (z-target u m t)) (mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr h1))) hd
      exact_mod_cast h.2
    refine le_trans (le_add_of_nonneg_right (b:=(↑(count t s).count-2*((count t s).lo:ℝ))*
      (target u m t-z)) (mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr h1))) hr
    exact_mod_cast h.1
  rw [Nat.cast_zero,mul_zero]
  clear h
  induction s with
  | nil => exact le_rfl
  | cons b s ih =>
    rw [total]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) ih

end Multi

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Multi.credit_le
