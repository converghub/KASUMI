import BuriedFVReduced
import BuriedFVClock

/-! Full conservative backward Euler for all nonnegative step lengths, including the heat-exchange denominator and the positive squared-slip correction. -/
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

def backZ (a : Range) (z h : ℝ) := z/(1+scale a h)
def backD (a : Range) (z d h : ℝ) := (d + (z-backZ a z h)^2/2)/(1+nx a h)
def backward (a : Range) (D α z d h : ℝ) := row a D α (backZ a z h) (backD a z d h)

variable {h : ℝ} (hh : 0 ≤ h)
include hh

theorem solve_slip (a : Range) (z : ℝ) :
    (1+scale a h)*backZ a z h = z :=
  mul_div_cancel₀ _ (by linarith only [scale_nonneg a hh])

theorem solve_spread (a : Range) (z d : ℝ) :
    (1+nx a h)*backD a z d h = d+(z-backZ a z h)^2/2 :=
  mul_div_cancel₀ _ (by linarith only [nx_nonneg a hh])

theorem backward_slip (a : Range) (hz : 0 ≤ z) :
    0 ≤ backZ a z h ∧ backZ a z h ≤ z := by
  have hx := scale_nonneg a hh
  have hp : 0 ≤ backZ a z h := div_nonneg hz (show 0 ≤ 1+scale a h by positivity)
  exact ⟨hp,by linarith only [solve_slip hh a z,mul_nonneg hx hp]⟩

theorem backward_box (w : Box a z d) : Box a (backZ a z h) (backD a z d h) := by
  obtain ⟨hz,hl⟩ := backward_slip hh a w.nonneg
  have hn := nx_nonneg a hh
  have hx := scale_nonneg a hh
  have hy : 0 ≤ backD a z d h :=
    div_nonneg (add_nonneg (thermal_order w) (div_nonneg (sq_nonneg _) (by norm_num)))
      (by positivity)
  have hm : backZ a z h*(1+nx a h) ≤ z := by
    have ht : nx a h ≤ scale a h := by linarith only [nx_ratio a hh,hn]
    linarith only [mul_le_mul_of_nonneg_left ht hz,solve_slip hh a z]
  refine ⟨hz,hl.trans w.small,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+nx a h)
    rw [solve_spread hh a z d]
    have hp := mul_le_mul hl hm (mul_nonneg hz (by positivity)) w.nonneg
    linarith only [hp,w.floor,sq_nonneg (z-backZ a z h)]
  linarith only [solve_spread hh a z d,w.budget,mul_nonneg hn hy,
    mul_le_mul_of_nonneg_right hl hz]

theorem back_update (a : Range) (z d : ℝ) :
    Reduced a h z d (backZ a z h) (backD a z d h) (backZ a z h) (backD a z d h) := by
  have hs : density a*(backZ a z h-z) = h*(-kappa*backZ a z h) := by
    linear_combination density a * solve_slip hh a z - backZ a z h * paid a h
  refine ⟨hs,?_⟩
  unfold mixed
  linear_combination density a * solve_spread hh a z d -
    backD a z d h * heat_clock a h + backZ a z h * hs

theorem backward_step (w : Box a z d) :
    FVStep D L hL h (row a D α z d) (backward a D α z d h) (backward a D α z d h) :=
  solve_row D α L hL w (backward_box hh w) (backward_box hh w) (back_update hh a z d)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.solve_slip
#print axioms Kasumi.BuriedFV.solve_spread
#print axioms Kasumi.BuriedFV.backward_slip
#print axioms Kasumi.BuriedFV.backward_box
#print axioms Kasumi.BuriedFV.back_update
#print axioms Kasumi.BuriedFV.backward_step
