import DeepFloorQuote
import DeepFloorEligible

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band


variable {X Y d z R T Q M : ℝ}

structure Pass (K : Kernel 128 80 X Y d) (z R T Q M : ℝ) where
  n : ℕ
  a : ℝ
  b : ℝ
  B : ℝ
  D : ℝ
  C : ℝ
  F : ℝ
  pos : 0 < D
  free : 0 ≤ B
  route : Transit 128 80 n (1+z) (X+B) Y (R+B) T (Q-B) a b D C M
  table : Gale.Table K (1+z) (R-a) (T-b) B n F

namespace Pass
variable {K : Kernel 128 80 X Y d} (P : Pass K z R T Q M)
    (r : ℝ) (A : Finset Place)

def pay := (∑ p, Gale.charge K (1+z) (R-P.a) (T-P.b) P.B (r*P.B) P.n A p)/P.D

def rate := P.F/P.D

theorem nonneg : 0 ≤ P.pay r A :=
  div_nonneg (sum_nonneg fun _ _ => Gale.positive ..) P.pos.le

theorem scale {m : ℝ} (hr : |r| ≤ 1) (hm : 0 ≤ m) : |r*m| ≤ m := by
  rw [abs_mul,abs_of_nonneg hm]
  exact mul_le_of_le_one_left hm hr

theorem support (hr : |r| ≤ 1) (hz : |drift 128 80 A.card| ≤ z)
    (hu : K.H.invoice A < 1) (hv : K.V.invoice A < 1) (hp : P.pay r A < 1) :
    Nonempty (Adjust (bias (K.H.atEdge A) (r*Q)) (K.V.atEdge A) (R+Q) T (2*M)) := by
  have hc : bounded (K.H.atEdge A) (K.V.atEdge A) (1+z) := by
    intro y x
    rw [K.divergence]
    refine (abs_sub _ _).trans (add_le_add ?_ hz)
    unfold signs; split <;> simp
  have hx (p : Place) : |bias (K.H.atEdge A) (r*P.B) p| ≤ X+P.B :=
    (abs_add_le _ _).trans (add_le_add (K.H.small A hu p) (scale r hr P.free))
  rw [pay,div_lt_iff₀ P.pos,one_mul] at hp
  have he := Gale.covers (K:=K) (z:=r*P.B) (B:=P.B) (A:=1+z) (U:=R-P.a) (V:=T-P.b)
    A P.route.length
  rw [show R-P.a+P.B=R+P.B-P.a by ring] at he
  have ht := P.route.mount (same_source hc (r*P.B)) hx (K.V.small A hv)
    (Gale.positive A) hp.le he (scale r hr P.route.signQ)
  rw [show bias (bias (K.H.atEdge A) (r*P.B)) (r*(Q-P.B)) =
    bias (K.H.atEdge A) (r*Q) by ext; unfold bias; ring,show R+P.B+(Q-P.B)=R+Q by ring] at ht
  exact ht

theorem moment (hr : |r| ≤ 1) (p : ℕ) :
    mass univ p (P.pay r) ≤ (Fintype.card Place).choose p * P.rate := by
  unfold mass pay rate
  rw [← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (P.table _ (scale r hr P.free) p) P.pos.le
end Pass

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.Pass.support
#print axioms Kasumi.Grid.Deep.Tide.Pass.moment
