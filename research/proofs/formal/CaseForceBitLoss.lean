import CaseForceParadox

/-! Outward enclosure of the complete weighted squared error. 200 Euclidean
divisions enclose the cost at the polished predictor. Orthogonality and
Cauchy–Schwarz control the remaining projection error in the same norm.
No reference solution or floating arithmetic enters the check. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork Kasumi.CaseForce.Binary64 Kasumi.WallLedger

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- The input stores conductances multiplied by 2^53. Report the physical
weighted square in units of 10^(-53). -/
def lossFactor : ℤ := 10^53 * 2^53
def lossScale : ℝ := (lossFactor:ℝ) / (scale:ℝ)^2
def lossTerm (s : Code) (i : Edge) : ℤ :=
  lossFactor * (pick rows s i - pred polished i)^2 / (scale^2 * cube.w i)
def lossFloor (s : Code) : ℤ := total (lossTerm s)
def lossVector (s : Code) := vec (pick rows s) - vec (pred polished)
def lossCorrection := Q (model cube admissible) (vec polished.h)

theorem loss_floor_values :
    lossFloor 3 = 6554229100246171830925 ∧
    lossFloor 2 = 6546621783735937312841 ∧
    lossFloor 20 = 6551997632098517050343 ∧
    lossFloor 28 = 6551145060524146197461 := by decide +kernel

theorem loss_data :
    every (fun i => decide (6000000000000000 ≤ cube.w i)) = true ∧
    lossFactor * total (fun i => polished.h i * polished.h i) * 10^17 ≤
      5 * 6000000000000000 * scale^2 := by decide +kernel

theorem loss_scale_pos : 0 < lossScale :=
  div_pos (by norm_num [lossFactor]) (pow_pos scale_pos _)

theorem loss_div (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ):ℝ) ≤ (a:ℝ) / b ∧ (a:ℝ) / b ≤ ((a / b : ℤ):ℝ) + 1 := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · apply (div_le_iff₀ hp).mpr
    exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le

theorem loss_term_bound (s : Code) (i : Edge) :
    (lossTerm s i:ℝ) ≤ lossScale * (R (model cube admissible) i * (lossVector s i)^2) ∧
    lossScale * (R (model cube admissible) i * (lossVector s i)^2) ≤ (lossTerm s i:ℝ) + 1 := by
  have wi : 0 < cube.w i := lt_of_lt_of_le (by decide : (0:ℤ)<1) (admissible i)
  have sp : 0 < scale := by exact_mod_cast scale_pos
  have h := loss_div (lossFactor * (pick rows s i - pred polished i)^2)
    (scale^2 * cube.w i) (mul_pos (pow_pos sp _) wi)
  have e : lossScale * (R (model cube admissible) i * (lossVector s i)^2) =
      ((lossFactor * (pick rows s i - pred polished i)^2:ℤ):ℝ) /
        ((scale^2 * cube.w i:ℤ):ℝ) := by
    simp only [lossScale,R,model,lossVector,Pi.sub_apply,vec,
      Int.cast_mul,Int.cast_pow,Int.cast_sub]
    ring
  rw [e]
  exact h

theorem loss_sum_bound (s : Code) :
    (lossFloor s:ℝ) ≤ lossScale * sqN (R (model cube admissible)) (lossVector s) ∧
    lossScale * sqN (R (model cube admissible)) (lossVector s) ≤ (lossFloor s:ℝ) + 200 := by
  rw [lossFloor,total_eq,Int.cast_sum,sq_sum,Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => (loss_term_bound s i).1
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (loss_term_bound s i).2)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Edge,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_ofNat] using h

end Kasumi.CaseForce.Cube
#print axioms Kasumi.CaseForce.Cube.loss_floor_values
#print axioms Kasumi.CaseForce.Cube.loss_data
#print axioms Kasumi.CaseForce.Cube.loss_scale_pos
#print axioms Kasumi.CaseForce.Cube.loss_div
#print axioms Kasumi.CaseForce.Cube.loss_term_bound
#print axioms Kasumi.CaseForce.Cube.loss_sum_bound
