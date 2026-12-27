import BuriedWeakReading

/-! One pressure threshold per query. A trial pressure selects the query coordinate. No amplitude above the threshold is read. The inequality includes the specified value convention exactly on the shock. -/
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

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (k : Index T) (r : ℝ) (i : I) (z : ℝ)

def highPressure (L : I → ℝ) (i : I) (a : Range) (v : ℝ) : Bool :=
  decide (j i*((a.lo+1)/2)-L i ≤ v)

def margin (a : Range) (i : I) := j i*(a.lo-1)/2

def ask (a : Range) (D ξ r t : ℝ) (k : ℕ) (m : ℝ) :=
  lab D (site ξ k) r t (core a m t)

def bitOracle (a : Range) (D ξ r t : ℝ) (k : ℕ) (L : I → ℝ) (i : I)
    (sensor : ℝ → ℝ) (m : ℝ) :=
  highPressure L i a (sensor (ask a D ξ r t k m))

def pointPressure (t z : ℝ) (i : I) (X : ℝ) :=
  FrontHeat.p (g P.L P.hL i) (stateAt P T ξ t X z i)

def AccurateSensor (t : ℝ) (sensor : ℝ → ℝ) :=
  ∀ m, Admits a m →
    |sensor (ask a P.D ξ r t k.val m) -
      pointPressure P T ξ t z i (ask a P.D ξ r t k.val m)| < margin a i

theorem margin_pos (a : Range) : 0 < margin a i :=
  half_pos (mul_pos (SlipShock.j_pos i) (sub_pos.mpr a.strong))

theorem ray_order {q : ℝ} (hp : Admits a p) (hq : Admits a q) (ht : t ∈ times a) :
    core a q t ≤ core a p t ↔ p ≤ q := by
  have h₁ := sub_pos.mpr (strong hp)
  have h₂ := sub_pos.mpr (strong hq)
  have h₃ : 0 < lag a t := by linarith only [positive_factor ht]
  rw [core,core,mul_le_mul_iff_of_pos_right h₃,mul_le_mul_iff_of_pos_left (by norm_num : (0:ℝ)<2),
    fast (strong hq),fast (strong hp),add_le_add_iff_left,div_le_div_iff₀ h₂ h₁]
  constructor <;> intro h <;> linarith

theorem sample_level (hr : r^2=1) (ht : t ∈ times a) {m : ℝ} (hm : Admits a m) :
    pointPressure P T ξ t z i (ask a P.D ξ r t k.val m) =
    (if T.points.get k ≤ m then j i*T.points.get k else j i) - P.L i := by
  have hv := narrow hm ht
  unfold pointPressure ask FrontHeat.p
  rw [pressure_on_ray P T ξ k r hr ht ((window_pos a).trans_le hv.1)
    (hv.2.trans (by norm_num)) z i]
  simp only [ray_order (ok T k) hm ht,g]

theorem robust_bit (hr : r^2=1) (ht : t ∈ times a)
    {sensor : ℝ → ℝ} (hs : AccurateSensor P T ξ k r i z t sensor) {m : ℝ} (hm : Admits a m) :
    bitOracle a P.D ξ r t k.val P.L i sensor m = decide (T.points.get k ≤ m) := by
  have he := hs m hm
  rw [sample_level P T ξ k r i z hr ht hm] at he
  unfold bitOracle highPressure
  have hj := SlipShock.j_pos i
  unfold margin at he
  by_cases h : T.points.get k ≤ m
  · rw [if_pos h] at he
    rw [decide_eq_true h,decide_eq_true]
    linarith only [(abs_lt.mp he).1,mul_le_mul_of_nonneg_left (ok T k).1 hj.le]
  rw [if_neg h] at he
  rw [decide_eq_false h,decide_eq_false]
  linarith only [(abs_lt.mp he).2]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.margin_pos
#print axioms Kasumi.BuriedWeak.ray_order
#print axioms Kasumi.BuriedWeak.sample_level
#print axioms Kasumi.BuriedWeak.robust_bit
