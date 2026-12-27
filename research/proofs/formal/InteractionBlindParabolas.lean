import InteractionBlindTilt

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

variable (G : Blind) (s : Instant a) {k m N : ℕ} {v : Channels} {d z : ℝ}

def capD (a : Range) (N k m : ℕ) :=
  if 0 < 1+cutSlope G (lastCut G)
  then 4*N*(1-cutSlope G (lastCut G))/(1+cutSlope G (lastCut G))
  else fixedExcess a k m+a.hi-1
def firstRoot (k m : ℕ) :=
  fixedExcess a k m + rootLo (spreadScale s) 1
    (cutBase G (firstCut G)-spreadScale s*baseContrast a k m)
def lastRoot (k m : ℕ) :=
  fixedExcess a k m + rootHi (spreadScale s) 1
    (cutBase G (firstCut G)-spreadScale s*baseContrast a k m)

theorem tilt_cap (h : admissibleRow a N k m d) :
    2*lowShare s N d-spreadScale s*d ≤ -(cutSlope G (lastCut G)*(spreadScale s*d)) ↔
    d ≤ capD G a N k m := by
  let b := cutSlope G (lastCut G)
  have e : curve (spreadScale s) N (-(b*(spreadScale s*d))) d =
      spreadScale s*d*((1+b)*d-4*N*(1-b)) := by unfold curve;ring
  have hl := mul_pos (scale_positive s) (excess_positive h)
  rw [low_parabola s h,e,←mul_zero (spreadScale s*d),mul_le_mul_iff_of_pos_left hl,sub_nonpos,capD]
  split_ifs with h'
  · exact (le_div_iff₀' h').symm
  have hb : b ≤ 1 := (ends_unit G).2.2
  have hm := h.2.2
  unfold remainderP at hm
  exact iff_of_true ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h') (excess_positive h).le).trans
    (mul_nonneg (by positivity) (sub_nonneg.mpr hb))) (by linarith only [hm])

theorem first_parabola (h : admissibleRow a N k m d) :
    cutBase G (firstCut G) ≤ 2*highShare s k m d-spreadScale s*d ↔
      d ≤ firstRoot G s k m ∨ lastRoot G s k m ≤ d := by
  rw [high_parabola s h,curve_above (scale_positive s),firstRoot,lastRoot]
  simp only [sub_le_iff_le_add,le_sub_iff_add_le,add_comm (fixedExcess a k m)]

theorem both_upper (h : admissibleRow a N k m d) :
    2*lowShare s N d-spreadScale s*d ≤ -cut G (lastCut G) (spreadScale s*d) ↔
    0 ≤ disc (spreadScale s) N (-cutBase G (lastCut G)) ∧
    d ∈ Icc (rootLo (spreadScale s) N (-cutBase G (lastCut G)))
      (rootHi (spreadScale s) N (-cutBase G (lastCut G))) ∧ d ≤ capD G a N k m := by
  have hm (x y : ℝ) : -max x y=min (-x) (-y) := by
    rcases le_total x y with hl|hl
    · rw [max_eq_right hl,min_eq_right (neg_le_neg hl)]
    rw [max_eq_left hl,min_eq_left (neg_le_neg hl)]
  rw [cut,hm,le_min_iff,tilt_cap G s h,low_parabola s h,
    curve_below (scale_positive s),and_assoc]

theorem both_lower (hc : 0 < G.c.2+G.e) (h : admissibleRow a N k m d) :
    cut G (firstCut G) (spreadScale s*d) ≤ 2*highShare s k m d-spreadScale s*d ↔
    (d ≤ firstRoot G s k m ∨ lastRoot G s k m ≤ d) ∧
      (d ≤ angledLo G a k m ∨ angledHi G a k m ≤ d) := by
  rw [cut,max_le_iff,first_parabola G s h,tilted_exclusion G s hc h]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.tilt_cap
#print axioms Kasumi.Interaction.first_parabola
#print axioms Kasumi.Interaction.both_upper
#print axioms Kasumi.Interaction.both_lower
