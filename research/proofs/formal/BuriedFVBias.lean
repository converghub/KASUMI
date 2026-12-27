import BuriedFVScaled

/-! The arithmetic mean of the two heat increments overestimates the exact semi-discrete heat. The normalized leading term is four thirds of the sum of cubed step scales. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

def bias (a : Range) (H : List ℝ) :=
  2*decay (increments a H).sum - (gain a implicitStep H)^2 - (gain a predictor H)^2
def separation (a : Range) (H : List ℝ) :=
  (gain a implicitStep H)^2-(gain a predictor H)^2

theorem transfer_floor {X : List ℝ} (w : Small X) :
    6/7 ≤ transfer X := by linarith only [linear_lower w,w.upper]

theorem tail_cap {X : List ℝ} (w : Small X) :
    P X 5 ≤ X.sum^2*P X 3 := by
  have ht := List.sum_nonneg w.nonneg
  linarith only [Pnext w 4,mul_le_mul_of_nonneg_left (Pnext w 3) ht]

variable (w : Schedule a H)
include w

theorem separation_bounds :
    3/2*P (increments a H) 2 ≤ separation a H ∧ separation a H ≤ 2*P (increments a H) 2 := by
  have hs := envelope w
  have hn := Pnonneg (small_increments w) 2
  have he := hs.forward.trans hs.backward
  have hl : 13/14 ≤ gain a predictor H := by
    linarith only [hs.linear,window_clock (allowed_time w)]
  have hu := add_le_add hs.bounded (he.trans hs.bounded)
  have hx : (3:ℝ)/2 ≤ gain a predictor H * (gain a implicitStep H + gain a predictor H) := by
    have hp := mul_le_mul hl (add_le_add (hl.trans he) hl) (by norm_num) hs.positive.le
    linarith only [hp]
  have hv : 0 ≤ gain a implicitStep H + gain a predictor H := by
    linarith only [hl,he]
  unfold separation
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hx hn,mul_le_mul_of_nonneg_right (gain_gap_lower w) hv]
  linarith only [mul_le_mul_of_nonneg_right (gain_gap w) hv,mul_le_mul_of_nonneg_left hu hn]

theorem bias_lower :
    (4/3-11/3*(increments a H).sum)*P (increments a H) 3 ≤ bias a H := by
  have hs := small_increments w
  have he := envelope w
  have hv := (decay_interval hs).1
  have hs2 := pow_le_pow_left₀ (sub_nonneg.mpr (he.forward.trans he.backward)) (gain_gap w) 2
  have hh := mul_le_mul_of_nonneg_right (linear_lower hs) (Pnonneg hs 3)
  have hf := mul_nonneg (transfer_pos hs).le (Pnonneg hs 5)
  have hc : (P (increments a H) 2)^2 ≤ (increments a H).sum*P (increments a H) 3 := Pcauchy hs 1
  unfold bias
  unfold lower adjustment at hv
  rw [gain_pair] at hv hh hf
  linarith only [hv,hs2,hh,hf,hc]

theorem bias_upper :
    bias a H ≤ (4/3+(increments a H).sum^2)*P (increments a H) 3 := by
  have hs := small_increments w
  have he := (decay_interval hs).2
  have hl : 0 ≤ adjustment (increments a H)+(increments a H).sum*P (increments a H) 5 :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Pnonneg hs 3))
      (mul_nonneg (by norm_num) (Pnonneg hs 5)))
      (mul_nonneg (List.sum_nonneg hs.nonneg) (Pnonneg hs 5))
  have hh := mul_le_of_le_one_left hl (pair_le_one hs)
  have hf : 2*(2/5+(increments a H).sum) ≤ 1 := by linarith only [hs.upper]
  unfold bias
  unfold upper adjustment at he
  unfold adjustment at hh
  rw [gain_pair] at he hh
  linarith only [he,hh,mul_le_mul_of_nonneg_right hf (Pnonneg hs 5),tail_cap hs,
    sq_nonneg (gain a implicitStep H-gain a predictor H)]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.transfer_floor
#print axioms Kasumi.BuriedFV.tail_cap
#print axioms Kasumi.BuriedFV.separation_bounds
#print axioms Kasumi.BuriedFV.bias_lower
#print axioms Kasumi.BuriedFV.bias_upper
