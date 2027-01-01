import shear_difference

/-! The two incident characteristics contribute the same diagonal to
water drag and to water stress relaxation. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

def incident : Field := fun t X =>
  (2-t)*(unitPulse (t-4*X)^2 + unitPulse (-t-4*X)^2)

def incidentPair : Field := fun t X =>
  (2-t)*unitPulse (t-4*X)*unitPulse (-t-4*X)

theorem square_tail {x y : ℝ} (hy : 1 ≤ y) :
    (∫ r in x..y, unitPulse r^2) = 128/315 - ∫ r in (0:ℝ)..x, unitPulse r^2 := by
  have hc := pulse_smooth.continuous.pow 2
  have hz : (∫ r in (1:ℝ)..y, unitPulse r^2) = 0 := by
    rw [intervalIntegral.integral_of_le hy]
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    simp [pulse_support r (Or.inr hr.1.le)]
  rw [eq_sub_iff_add_eq,add_comm,intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable _ _),hz,
    pulse_square_integral (by norm_num) le_rfl]
  norm_num [pulseSquarePrimitive]

theorem incident_slice {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ X in (-0.5:ℝ)..0, incident t X) =
    (2-t)/4 * (2*(128/315)) - (2-t)/4*pulseSquarePrimitive t := by
  have hc := pulse_smooth.continuous
  have hi (z : ℝ) : Continuous (fun X : ℝ => unitPulse (z-4*X)^2) := by fun_prop
  have hz : (∫ r in (0:ℝ)..(-t), unitPulse r^2) = 0 := by
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le (neg_nonpos.mpr ht.1)]
    simp only [neg_eq_zero]
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    simp [pulse_support r (Or.inl hr.2)]
  unfold incident
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi t).intervalIntegrable _ _) ((hi (-t)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_mul (fun r => unitPulse r^2) (by norm_num : (4:ℝ) ≠ 0) t,
    intervalIntegral.integral_comp_sub_mul (fun r => unitPulse r^2) (by norm_num : (4:ℝ) ≠ 0) (-t),
    mul_zero,sub_zero,sub_zero,square_tail (by linarith only [ht.1]),
    square_tail (x := -t) (by linarith only [ht.2]),hz,pulse_square_integral ht le_rfl,
    smul_eq_mul,smul_eq_mul]
  ring

theorem incident_moment : volumeWork (-0.5) 0 1 incident = (3/4)*(128/315)-32/495 := by
  have hc : Continuous (fun t : ℝ => (2-t)/4*(2*(128/315))) := by fun_prop
  have hp : Continuous (fun t : ℝ => (2-t)/4*pulseSquarePrimitive t) := by
    unfold pulseSquarePrimitive
    fun_prop
  have h : (∫ t in (0:ℝ)..1, (2-t)/4*(2*(128/315))) = (3/4)*(128/315) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ =>
      (2*x-x^2/2)/4*(2*(128/315))) _ (hc.intervalIntegrable _ _)]
    · norm_num
    · intro x _
      have d := hasDerivAt_id' x
      apply ((((d.const_mul 2).sub ((d.pow 2).div_const 2)).div_const 4).mul_const
        (2*(128/315))).congr_deriv
      norm_num
  rw [← h,← weighted_square_integral,← intervalIntegral.integral_sub
    (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht => incident_slice ht

theorem unreflected_moment (k : ℝ) :
    volumeWork (-0.5) 0 1 (fun t X => incident t X + k * incidentPair t X) =
    (3/4)*(128/315)-32/495 + k * volumeWork (-0.5) 0 1 incidentPair := by
  have hp := pulse_smooth.continuous
  have hi : Box (-0.5) 0 1 incident := by
    apply Continuous.continuousOn
    unfold Function.uncurry incident
    fun_prop
  have hj : Box (-0.5) 0 1 (fun t X => k * incidentPair t X) := by
    apply Continuous.continuousOn
    unfold Function.uncurry incidentPair
    fun_prop
  exact (plus_work (by norm_num) zero_le_one hi hj).trans
    (congrArg₂ (· + ·) incident_moment (work_scale _ _ _ k incidentPair))

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.square_tail
#print axioms Kasumi.Antiplane.incident_slice
#print axioms Kasumi.Antiplane.incident_moment
#print axioms Kasumi.Antiplane.unreflected_moment
