import ImpactGridBoxSignBound

/-!
The only subtraction with no uniform relative guarantee here is the one-sweep net
coefficient. The absolute bound still verifies its sign outside a small neighborhood
of zero.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

variable (r : Operating p T d)
include r

theorem time_width : width (timeFactor p T d (duration_pos r)) ≤ 1/10^140 := by
  rw [timeFactor]
  refine le_trans (narrow _ _ _) ?_
  rw [width_sub]
  exact (add_le_add (exact_absolute r) (cut_absolute r)).trans (by decide +kernel)

theorem net_width : width (netFactor p T d (duration_pos r)) ≤ 1/10^140 := by
  have hx : width (sub (finiteGain p T d) (gridCut p T d (duration_pos r))) ≤ 1/10^140 := by
    rw [width_sub]
    exact (add_le_add (gain_absolute r) (cut_absolute r)).trans (by decide +kernel)
  simp only [netFactor]
  split
  · exact (sub_le_sub le_rfl (le_max_right _ _)).trans hx
  exact hx

theorem time_relative :
    width (timeFactor p T d (duration_pos r)) ≤ 1/10^115 * (timeFactor p T d (duration_pos r)).lo :=
  (time_width r).trans (le_trans (by decide +kernel : (1:ℚ)/10^140 ≤ 1/10^115*(1/10^25))
    (mul_le_mul_of_nonneg_left ((rate_min r).trans (timeFactor_floor p (duration_pos r) d))
      (by norm_num)))

theorem net_relative (hj : 2 ≤ d.j) :
    width (netFactor p T d (duration_pos r)) ≤ 1/10^115 * (netFactor p T d (duration_pos r)).lo :=
  (net_width r).trans (le_trans (by decide +kernel : (1:ℚ)/10^140 ≤ 1/10^115*(1/10^25))
    (mul_le_mul_of_nonneg_left ((rate_min r).trans (netFactor_floor p (duration_pos r) d hj))
      (by norm_num)))

theorem frozen_relative (hj : d.j = 0) :
    width (netFactor p T d (duration_pos r)) ≤ 1/10^142 * -(netFactor p T d (duration_pos r)).hi := by
  rw [netFactor_frozen _ _ _ hj,width_neg]
  simpa only [neg,neg_neg] using cut_relative r

theorem residual_sign :
    let z := net (meshStep T d.n) d.n d.j
    let s := netFactor p T d (duration_pos r)
    (1/10^140 < z → 0 < s.lo) ∧ (z < -(1/10^140) → s.hi < 0) := by
  intro z s
  have h := netFactor_holds p (duration_pos r) r.upper d
  have hw := (Rat.cast_le (K:=ℝ)).mpr (net_width r)
  rw [width,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hw
  have h₁ : (s.lo:ℝ) ≤ z := h.1
  have h₂ : z ≤ s.hi := h.2
  change (s.hi:ℝ)-s.lo ≤ 1/10^140 at hw
  constructor
  · intro hz
    exact Rat.cast_pos.mp (by linarith only [hz,h₂,hw] : (0:ℝ)<s.lo)
  intro hz
  apply (Rat.cast_lt (K:=ℝ)).mp
  rw [Rat.cast_zero]
  linarith only [hz,h₁,hw]

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.time_width
#print axioms Kasumi.Impact.Port.GridBox.net_width
#print axioms Kasumi.Impact.Port.GridBox.time_relative
#print axioms Kasumi.Impact.Port.GridBox.net_relative
#print axioms Kasumi.Impact.Port.GridBox.frozen_relative
#print axioms Kasumi.Impact.Port.GridBox.residual_sign
