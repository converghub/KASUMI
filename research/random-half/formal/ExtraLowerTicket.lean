import ExtraLowerPrice
import ExtraLowerMirrored

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {d e X Y R T M z : ℝ} {p : ℕ}

structure Ticket (K : Kernel 128 64 X Y d) (z R T M : ℝ) where
  n : ℕ
  a : ℝ
  b : ℝ
  D : ℝ
  B : ℝ
  F : ℝ
  pos : 0 < D
  route : Routing 128 64 n (1+z) X Y R T a b D B M
  charges : Bill.Table K (1+z) (R-a) (T-b) n F

namespace Ticket
variable {K : Kernel 128 64 X Y d}
  (t : Ticket K z R T M) (A : Finset Tile)

def loss := (∑ p, Bill.charge K (1+z) (R-t.a) (T-t.b) t.n A p)/t.D

def rate := t.F/t.D

theorem nonneg : 0 ≤ t.loss A :=
  div_nonneg (sum_nonneg fun _ _ => Bill.positive ..) t.pos.le

theorem support (hz : |drift 128 64 A.card| ≤ z)
    (hu : K.H.invoice A < 1) (hv : K.V.invoice A < 1) (ht : t.loss A < 1) :
    Nonempty (Adjust (K.H.atEdge A) (K.V.atEdge A) R T (2*M)) := by
  have hc : bounded (K.H.atEdge A) (K.V.atEdge A) (1+z) := by
    intro y x
    rw [K.divergence]
    refine (abs_sub _ _).trans (add_le_add ?_ hz)
    unfold signs; split <;> simp
  rw [loss,div_lt_iff₀ t.pos,one_mul] at ht
  exact t.route.smooth hc (K.H.small A hu) (K.V.small A hv)
    (Bill.positive A) ht.le (Bill.covers A t.route.length)

theorem expected (p : ℕ) :
    mass univ p t.loss ≤ (Fintype.card Tile).choose p * t.rate := by
  unfold mass loss rate
  rw [← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (t.charges p) t.pos.le

end Ticket

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Ticket.support
#print axioms Kasumi.Grid.Extra.Ticket.expected
