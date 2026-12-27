import OpticAccuracy
import OpticTable

/-! Switching widths are rational. The selector compares the requested six-output target to the gap there. It never solves for the unknown critical pressure. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}

def test (N : ℕ) (b δ τ R : ℚ) (j : ℕ) :=
  decide (R≤32*τ*heatGap N b (δ*breakAt N j))

structure Trial (a : Range) (N : ℕ) (b δ τ R : ℚ) (v : ℝ) : Prop where
  order : 2≤N
  floor : (b:ℝ)=Transfer.base a
  width : (δ:ℝ)=depthOf a
  time : 0<(τ:ℝ)
  left : a.lo<v
  right : v<a.hi
  target : (R:ℝ)=rateGoal a N τ v

variable (h : Trial a N b δ τ R v)

theorem interpolation (ha : a.lo<a.hi) (hx : 0<x) (hx' : x<1) :
    Admits a (a.lo+(a.hi-a.lo)*x) := by
  have hw := sub_pos.mpr ha
  exact ⟨le_add_of_nonneg_right (mul_pos hw hx).le,by
    linarith only [mul_lt_mul_of_pos_left hx' hw]⟩

include h
theorem test_exact (hk : N≤k) :
    test N b δ τ R k=true ↔ percent a v≤(breakAt N k:ℝ) := by
  have hn := h.order
  have ha := h.left.trans h.right
  have hx := interpolation ha
    (show 0<(breakAt N k:ℝ) by exact_mod_cast threshold_pos (by omega) hk)
    (show (breakAt N k:ℝ)<1 by exact_mod_cast ceiling hn hk)
  have hv : Admits a v := ⟨h.left.le,h.right.le⟩
  have he : axis a N (a.lo+(a.hi-a.lo)*(breakAt N k:ℝ)) =
      heatGap N (Transfer.base a) (depthOf a*(breakAt N k:ℝ)) := by
    rw [axis,cutoff_value hn hx,depthOf]
    ring_nf
  rw [test,decide_eq_true_eq,←Rat.cast_le (K:=ℝ),h.target,
    Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,rational_gap,Rat.cast_mul,
    h.floor,h.width,←he,rateGoal,mul_le_mul_iff_of_pos_left (mul_pos (by norm_num) h.time),
    (Transfer.growing hn a).le_iff_le hv hx,percent,div_le_iff₀ (sub_pos.mpr ha)]
  constructor <;> intro hi <;> linarith only [hi]

theorem monotone_test (hi : N≤ i) (hj : i≤j) (hs : test N b δ τ R i=true) :
    test N b δ τ R j=true :=
  (test_exact h (hi.trans hj)).mpr (((test_exact h hi).mp hs).trans
    (by exact_mod_cast later h.order hi hj))

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.interpolation
#print axioms Kasumi.Buried.Moment.Higher.Optic.test_exact
#print axioms Kasumi.Buried.Moment.Higher.Optic.monotone_test
