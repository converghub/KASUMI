import BuriedWeakEntropy

/-! A C¹ transition with exact zero and one plateaux, proved directly from the fundamental theorem of calculus and evaluated by a real arithmetic formula. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
def ramp (x : ℝ) := ∫ s in (0:ℝ)..x, 2*max 0 s

theorem ramp_closed (x : ℝ) : ramp x = (max 0 x)^2 := by
  rcases le_total x 0 with h|h
  · rw [ramp,intervalIntegral.integral_symm,max_eq_left h,integral_zero_on h]
    · norm_num
    intro t ht
    rw [max_eq_left ht.2,mul_zero]
  have he (t : ℝ) : HasDerivAt (fun r : ℝ => r^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).pow 2
  have hv : Continuous (fun r : ℝ => 2*r) := continuous_const.mul continuous_id
  rw [ramp,max_eq_right h,show x^2 = x^2-(0:ℝ)^2 by ring,
    ←intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r : ℝ => r^2)
      (fun t _ => he t) (hv.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  intro t ht
  simp only [max_eq_right ht.1]

theorem ramp_C1 : ContDiff ℝ 1 ramp := by
  have hc : Continuous (fun r : ℝ => 2*max 0 r) := continuous_const.mul
    (continuous_const.max continuous_id)
  have hd (x : ℝ) : HasDerivAt ramp (2*max 0 x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt,?_⟩
  rw [show deriv ramp = fun x => 2*max 0 x from funext fun x => (hd x).deriv]
  exact hc

def stepUp (δ x : ℝ) := ramp x / (ramp x+ramp (δ-x))

theorem ramp_pos {x : ℝ} (hx : 0 < x) : 0 < ramp x := by
  rw [ramp_closed,max_eq_right hx.le]
  exact sq_pos_of_pos hx

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by rw [ramp_closed]; exact sq_nonneg _

theorem ramp_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  rw [ramp_closed,max_eq_left hx]
  norm_num

theorem step_C1 {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (stepUp δ) := by
  apply ramp_C1.div (ramp_C1.add (ramp_C1.comp (contDiff_const.sub contDiff_id)))
  intro x
  rcases lt_or_ge 0 x with hx|hx
  · exact (add_pos_of_pos_of_nonneg (ramp_pos hx) (ramp_nonneg _)).ne'
  exact (add_pos_of_nonneg_of_pos (ramp_nonneg _)
    (ramp_pos (sub_pos.mpr (hx.trans_lt hδ)))).ne'

theorem step_nonnegative (δ x : ℝ) : 0 ≤ stepUp δ x :=
  div_nonneg (ramp_nonneg _) (add_nonneg (ramp_nonneg _) (ramp_nonneg _))

theorem step_left (δ : ℝ) {x : ℝ} (hx : x ≤ 0) : stepUp δ x = 0 := by
  rw [stepUp,ramp_zero hx,zero_div]

theorem step_right {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : stepUp δ x = 1 := by
  rw [stepUp,ramp_zero (sub_nonpos.mpr hx),add_zero,div_self (ramp_pos (hδ.trans_le hx)).ne']

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.ramp_closed
#print axioms Kasumi.BuriedWeak.ramp_C1
#print axioms Kasumi.BuriedWeak.ramp_pos
#print axioms Kasumi.BuriedWeak.ramp_nonneg
#print axioms Kasumi.BuriedWeak.ramp_zero
#print axioms Kasumi.BuriedWeak.step_C1
#print axioms Kasumi.BuriedWeak.step_nonnegative
#print axioms Kasumi.BuriedWeak.step_left
#print axioms Kasumi.BuriedWeak.step_right
