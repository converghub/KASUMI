import LargeLowerAnchor
import LargeLowerReceipt

/-! Reconstruct the segment stencil by cyclic summation of the same stored face array. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

namespace Cert
variable {h w Q l S U D : ℕ} [NeZero h] [NeZero w] {R T T' d e : ℝ} {a : Grid}

def arcGrid (w l : ℕ) (a : Grid) : Grid :=
  fun y x => acc (fun j => a y ((x+j)%w)) l

omit [NeZero h] in
theorem arc_eq (H : Wave h w R d) (ha : H.weight = value Q a)
    (hQ : 0<Q) (hl : 0<l) (i : Label h w) :
    H.arc l i = (l:ℝ)*value (Q*l) (arcGrid w l a) i := by
  have hx (j : ℕ) : (i.2+(j:Fin w)).val=(i.2.val+j)%w := by
    rw [← Fin.val_natCast,Nat.cast_add,Fin.cast_val_eq_self]
  simp only [Wave.arc,ha,value,arcGrid,hx,acc_nat,Nat.cast_sum,Nat.cast_mul,
    ← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  field_simp
  ring

structure Coupon (h w Q l : ℕ) (a : Grid) (T e : ℝ) where
  U : ℕ
  D : ℕ
  S : ℕ
  B : ℕ
  cost : totalCost h w (Q*l) S U D (arcGrid w l a) 0 = B
  size : 5000 ≤ h*w
  numer : 0<U
  denom : 0<D
  scale : 0<S
  length : 0<l
  energy : (B/S:ℝ) ≤ 30
  tilt : (B/S:ℝ)/(999/1000)+1/10000 ≤ ((U/D:ℝ)/l)*T-e

theorem Coupon.bound (c : Coupon h w Q l a T e) (hQ : 0<Q)
    (K : Kernel h w R T' d) (ha : K.H.weight = value Q a) :
    (∑ i, Tilt.price (((c.U/c.D:ℝ)/l)*K.H.arc l i)) ≤ (c.B/c.S:ℝ) := by
    have ht := totalCost_le (h:=h) (w:=w) (arcGrid w l a)
      (Nat.mul_pos hQ c.length) c.scale c.denom c.U 0
    rw [c.cost] at ht
    refine le_trans ?_ ht
    apply sum_le_sum
    intro i _
    dsimp only
    rw [Phase.trim_same,arc_eq K.H ha hQ c.length,
      ← mul_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr c.length : (0:ℝ)<l).ne']
    ring_nf
    exact le_rfl

def Coupon.probe (c : Coupon h w Q l a T e) (hQ : 0<Q)
    (K : Kernel h w R T' d) (ha : K.H.weight = value Q a) :
    Probe (K.H.arc l) T e where
  t := (c.U/c.D:ℝ)/l
  large := by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact c.size
  slope := div_pos (div_pos (Nat.cast_pos.mpr c.numer) (Nat.cast_pos.mpr c.denom))
    (Nat.cast_pos.mpr c.length)
  skew := K.H.arc_skew K.oddH l
  energy := (c.bound hQ K ha).trans c.energy
  tilt := (add_le_add_right (div_le_div_of_nonneg_right
    (c.bound hQ K ha) (by norm_num : (0:ℝ)≤999/1000)) _).trans c.tilt

end Cert

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Cert.Coupon.probe
