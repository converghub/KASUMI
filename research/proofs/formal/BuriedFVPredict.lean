import BuriedFVReduced
import BuriedFVClock

/-! A single Picard evaluation of the conservative equations from the old state. Forward Euler puts a negative squared-slip correction in the heat contrast. -/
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

def predZ (a : Range) (z h : ℝ) := z*(1-scale a h)
def predD (a : Range) (z d h : ℝ) := (1-nx a h)*d-(z-predZ a z h)^2/2
def predict (a : Range) (D α z d h : ℝ) := row a D α (predZ a z h) (predD a z d h)

variable {h : ℝ} (hh : Safe a h)
include hh

theorem predictor_slip (hz : 0 ≤ z) :
    0 ≤ predZ a z h ∧ predZ a z h ≤ z :=
  ⟨mul_nonneg hz (sub_nonneg.mpr hh.limited),
    mul_le_of_le_one_right hz (sub_le_self _ (scale_nonneg a hh.nonneg))⟩

theorem predictor_box (w : Box a z d) : Box a (predZ a z h) (predD a z d h) := by
  obtain ⟨hz,hl⟩ := predictor_slip hh w.nonneg
  have hn := nx_nonneg a hh.nonneg
  have hx := scale_nonneg a hh.nonneg
  have hy := nx_ratio a hh.nonneg
  have hm : 0 ≤ 1-nx a h := by linarith only [hy,hh.limited]
  refine ⟨hz,hl.trans w.small,?_,?_⟩ <;> unfold predD predZ
  · have he : 0 ≤ 6*scale a h-3*nx a h-7/2*scale a h^2 := by
      linarith only [hy,hx,mul_le_of_le_one_left hx hh.limited]
    linarith only [mul_le_mul_of_nonneg_right w.floor hm,mul_nonneg (sq_nonneg z) he]
  linarith only [w.budget,mul_nonneg hn (thermal_order w),mul_nonneg hx (sq_nonneg z)]

omit hh in
theorem predict_update (a : Range) (z d h : ℝ) :
    Reduced a h z d (predZ a z h) (predD a z d h) z d := by
  constructor
  · unfold predZ
    linear_combination -z * paid a h
  unfold mixed predD predZ
  linear_combination -d * heat_clock a h - z^2 * paid a h

theorem predictor_step (w : Box a z d) :
    FVStep D L hL h (row a D α z d) (predict a D α z d h) (row a D α z d) :=
  solve_row D α L hL w (predictor_box hh w) w (predict_update a z d h)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.predictor_slip
#print axioms Kasumi.BuriedFV.predictor_box
#print axioms Kasumi.BuriedFV.predict_update
#print axioms Kasumi.BuriedFV.predictor_step
