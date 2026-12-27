import BuriedWeakTwins

/-! A single local weak current probe and the common coarse history. This is an exact worst-case risk for the two specified competing trains. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable {d x : ℝ} {n : ℕ} (P : Setup) (K : Fits a d n x)
    (ξ : ℝ) (B : Rect) (r t₀ t₁ : ℝ) (i : I) (z : ℝ)

variable (hn : 1 ≤ n) (hy : t ∈ times a)
include hn hy

theorem twin_gap :
    twinHeat P K z t false - twinHeat P K z t true = 64*t*separated d n x :=
  shock_gap P.D P.b z P.α P.L P.hL t K hy hn

theorem twin_order :
    twinHeat P K z t true ≤ twinHeat P K z t false := by
  rw [←sub_nonneg,twin_gap P K z hn hy]
  exact mul_nonneg (mul_nonneg (by norm_num) hy.1)
    (separated_pos d n x K.pos (a.strong.trans_le K.lo)).le

variable {t₀ t₁} (hc : Continuous P.b) (hr : r^2=1) (ht : t₀ < t₁)
    (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hc hr ht hj hb

theorem sharp_threshold {ε : ℝ} (he : 0 ≤ ε) :
    IsLeast (twoPoint (twinHistory P K z) (twinMeasurement P K ξ B r t₀ t₁ i)
      (twinHeat P K z t) ε)
      (if 4*ε < j i*d then 0 else 32*t*separated d n x) := by
  have h := beyond_history P K ξ B r i z hc hr ht hj hb hn
  have hp := two_optimal _ _ (twinHeat P K z t) ε h.1 h.2.le (twin_order P K z hn hy) he
  rw [probe_gap P K ξ B r i hc hr ht hj hb,twin_gap P K z hn hy] at hp
  simp only [show 2*ε < j i*d/2 ↔ 4*ε < j i*d by constructor <;> intro hh <;> linarith,
    show 64*t*separated d n x/2 = 32*t*separated d n x by ring] at hp
  exact hp

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.twin_gap
#print axioms Kasumi.BuriedWeak.twin_order
#print axioms Kasumi.BuriedWeak.sharp_threshold
