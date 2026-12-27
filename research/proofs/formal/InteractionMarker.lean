import FanFamily
import BuriedWeakGate
import BuriedWeakSmooth

/-! Global C¹ continuation of the material label for the sole purpose of
    applying the strip theorem. Nothing on the physical half-space is changed. -/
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

open Real

def label (a : Range) (p u : ℝ) := mark a p u + ramp (start a - mark a p u)
def slope (a : Range) (p u : ℝ) :=
  (1 - 2 * max 0 (start a - mark a p u)) * (compressed p/(p-1))

theorem ramp_deriv (x : ℝ) : HasDerivAt ramp (2*max 0 x) x := by
  have hc : Continuous (fun u : ℝ => 2*max 0 u) := continuous_const.mul
    (continuous_const.max continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem label_lower (a : Range) (p x : ℝ) : 1/2 < label a p x := by
  rw [label,ramp_closed]
  rcases le_total (start a) (mark a p x) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    linarith only [h,start_lower a]
  rw [max_eq_right (sub_nonneg.mpr h)]
  have hh : 3/4 < start a := by unfold start; linarith only [window_lt a]
  linarith only [hh,sq_nonneg (start a - mark a p x - 1/2)]

theorem label_pos (a : Range) (p x : ℝ) : 0 < label a p x := by
  linarith only [label_lower a p x]

theorem label_deriv (a : Range) (p x : ℝ) :
    HasDerivAt (label a p) (slope a p x) x := by
  have hd : HasDerivAt (mark a p) (compressed p*1/(p-1)) x :=
    (((hasDerivAt_id' x).const_mul (compressed p)).div_const (p-1)).const_add (start a)
  convert hd.add ((ramp_deriv _).comp x (hd.const_sub (start a))) using 1
  unfold slope
  ring

theorem label_cont (a : Range) (p : ℝ) : Continuous (label a p) :=
  continuous_iff_continuousAt.mpr (fun x => (label_deriv a p x).continuousAt)

theorem slope_cont (a : Range) (p : ℝ) : Continuous (slope a p) := by
  unfold slope mark
  fun_prop

theorem label_same {a : Range} {p x : ℝ} (h : Admits a p) (hx : 0 ≤ x) :
    label a p x = mark a p x ∧ slope a p x = compressed p/(p-1) := by
  have hle : start a ≤ mark a p x := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (rho_post (strong h)).le hx) (sub_pos.mpr (strong h)).le)
  simp [label,slope,ramp_zero (sub_nonpos.mpr hle),max_eq_left (sub_nonpos.mpr hle)]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.ramp_deriv
#print axioms Kasumi.Interaction.label_lower
#print axioms Kasumi.Interaction.label_pos
#print axioms Kasumi.Interaction.label_deriv
#print axioms Kasumi.Interaction.label_cont
#print axioms Kasumi.Interaction.slope_cont
#print axioms Kasumi.Interaction.label_same
