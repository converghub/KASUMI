import BuriedFVDirections

/-! Goal-oriented probe selection, including the case where the nonlinear observation cancels. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord


def noiseCost (c : Components) (z e v r : ℝ) :=
  |probeCoeff c| *(e*penalty z r) + |meanCoeff c r| *v

def tune (c : Components) (z e v : ℝ) :=
  if probeCoeff c=0 then sensitivity z/2 else
    if e ≤ v then -baseCoeff c/probeCoeff c else sensitivity z/2

def bestCost (c : Components) (z e v : ℝ) :=
  |probeCoeff c| *e*(sensitivity z/2) +
  (if probeCoeff c=0 then v else min e v)*|meanCoeff c (sensitivity z/2)|

variable {z e v : ℝ} (c : Components) (hz : 1 ≤ z)
include hz
theorem cost_split (e v r : ℝ) :
    noiseCost c z e v r = |probeCoeff c| *e*(sensitivity z/2) +
      e*|meanCoeff c r-meanCoeff c (sensitivity z/2)|+v*|meanCoeff c r| := by
  have hh : meanCoeff c r-meanCoeff c (sensitivity z/2) =
      (r-sensitivity z/2)*probeCoeff c := by unfold meanCoeff; ring
  rw [noiseCost,penalty_eq hz,hh,abs_mul]
  ring

theorem minimum_cost (e v : ℝ) :
    noiseCost c z e v (tune c z e v) = bestCost c z e v := by
  rw [cost_split c hz,bestCost,tune]
  by_cases hp : probeCoeff c=0
  · simp only [if_pos hp,sub_self,abs_zero,mul_zero,add_zero]
  rw [if_neg hp,if_neg hp]
  by_cases h : e ≤ v
  · have he : meanCoeff c (-baseCoeff c / probeCoeff c) = 0 := by
      rw [meanCoeff,div_mul_cancel₀ _ hp,add_neg_cancel]
    rw [if_pos h,min_eq_left h,he,zero_sub,abs_neg,abs_zero,mul_zero,add_zero]
  rw [if_neg h,min_eq_right (le_of_not_ge h),sub_self,abs_zero,mul_zero,add_zero]

theorem optimal_cost (he : 0 ≤ e) (hv : 0 ≤ v) (r : ℝ) :
    bestCost c z e v ≤ noiseCost c z e v r := by
  rw [cost_split c hz,bestCost]
  by_cases hp : probeCoeff c=0
  · simp [meanCoeff,hp]
  rw [if_neg hp]
  let a := meanCoeff c (sensitivity z/2)
  let b := meanCoeff c r
  have hh : |a| ≤ |b-a| + |b| := by
    rw [abs_sub_comm]
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  linarith only [mul_le_mul_of_nonneg_left hh (le_min he hv),
    mul_le_mul_of_nonneg_right (min_le_left e v) (abs_nonneg (b-a)),
    mul_le_mul_of_nonneg_right (min_le_right e v) (abs_nonneg b)]

theorem tuned_radius (he : 0 ≤ e) (hv : 0 ≤ v) (r : ℝ)
    {F : ℝ} (hF : 0 ≤ F) (N eE : ℝ) :
    worstError F N c (tune c z e v) (e*penalty z (tune c z e v)) v eE =
      F*bestCost c z e v + N*|solverCoeff c| *eE ∧
    F*bestCost c z e v + N*|solverCoeff c| *eE ≤
      worstError F N c r (e*penalty z r) v eE :=
  ⟨congrArg (fun t => F*t + N*|solverCoeff c| *eE) (minimum_cost c hz e v),
    add_le_add (mul_le_mul_of_nonneg_left (optimal_cost c hz he hv r) hF) le_rfl⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.cost_split
#print axioms Kasumi.BuriedFV.minimum_cost
#print axioms Kasumi.BuriedFV.optimal_cost
#print axioms Kasumi.BuriedFV.tuned_radius
