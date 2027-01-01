import shear_energy
import shear_pulse

/-! Exact space-time moments for a localized shear pulse.  Pulling back the
two outgoing characteristics leaves the same truncated integral of the
squared incident pulse, including the part outside its support. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

theorem pulse_mean :
    (∫ t in (0:ℝ)..1, decay t * unitPulse t) = 2/5 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ =>
    16/3*x^3 - 10*x^4 + 32/5*x^5 - 4/3*x^6) _ _]
  · norm_num
  · intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have m := fun (a : ℝ) (n : ℕ) => ((hasDerivAt_id' x).pow n).const_mul a
    apply ((((m (16/3) 3).sub (m 10 4)).add (m (32/5) 5)).sub (m (4/3) 6)).congr_deriv
    rw [decay,unitPulse,if_pos hx]
    norm_num
    ring
  · exact ((show Continuous decay by unfold decay; fun_prop).mul
      pulse_smooth.continuous).intervalIntegrable _ _

theorem slip_moment :
    (∫ t in (0:ℝ)..1, (decay t * unitPulse t)^2) = 160/693 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ =>
    256/5*x^5 - 640/3*x^6 + 2624/7*x^7 - 352*x^8 + 1664/9*x^9 -
    256/5*x^10 + 64/11*x^11) _ _]
  · norm_num
  · intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have m := fun (a : ℝ) (n : ℕ) => ((hasDerivAt_id' x).pow n).const_mul a
    have d := (((m (256/5) 5).sub (m (640/3) 6)).add (m (2624/7) 7)).sub (m 352 8)
    apply (((d.add (m (1664/9) 9)).sub (m (256/5) 10)).add (m (64/11) 11)).congr_deriv
    rw [decay,unitPulse,if_pos hx]
    norm_num
    ring
  · exact (((show Continuous decay by unfold decay; fun_prop).mul
      pulse_smooth.continuous).pow 2).intervalIntegrable _ _

def pulseSquarePrimitive (x : ℝ) :=
  256/5*x^5 - 512/3*x^6 + 1536/7*x^7 - 128*x^8 + 256/9*x^9

theorem pulse_square_integral {t a : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ 0) :
    (∫ r in a..t, unitPulse r^2) = pulseSquarePrimitive t := by
  have hc := pulse_smooth.continuous.pow 2
  have hz : (∫ r in a..0, unitPulse r^2) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := a) (b := 0) (E := ℝ)
      (μ := MeasureTheory.volume))
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro r hr
    simp [pulse_support r (Or.inl hr.2)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a 0) (hc.intervalIntegrable 0 t),hz,zero_add]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := pulseSquarePrimitive) _
    (hc.intervalIntegrable _ _)]
  · norm_num [pulseSquarePrimitive]
  · intro x hx
    rw [uIcc_of_le ht.1] at hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht.2⟩
    have m := fun (a : ℝ) (n : ℕ) => ((hasDerivAt_id' x).pow n).const_mul a
    have d := (((m (256/5) 5).sub (m (512/3) 6)).add (m (1536/7) 7)).sub (m 128 8)
    apply (d.add (m (256/9) 9)).congr_deriv
    rw [unitPulse,if_pos hx']
    norm_num
    ring

theorem weighted_square_integral :
    (∫ t in (0:ℝ)..1, (2-t)/4 * pulseSquarePrimitive t) = 32/495 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ =>
    64/15*x^6 - 1472/105*x^7 + 400/21*x^8 - 832/63*x^9 +
    208/45*x^10 - 64/99*x^11) _ _]
  · norm_num
  · intro x _
    have m := fun (a : ℝ) (n : ℕ) => ((hasDerivAt_id' x).pow n).const_mul a
    have d := (((m (64/15) 6).sub (m (1472/105) 7)).add (m (400/21) 8)).sub (m (832/63) 9)
    apply ((d.add (m (208/45) 10)).sub (m (64/99) 11)).congr_deriv
    norm_num [pulseSquarePrimitive]
    ring
  · apply Continuous.intervalIntegrable
    unfold pulseSquarePrimitive
    fun_prop

theorem reflected_moment :
    volumeWork (-0.5) 0 1 (fun t X => (2-t)*unitPulse (t+4*X)^2) = 32/495 := by
  rw [← weighted_square_integral,volumeWork]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  dsimp only
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_mul (fun r => unitPulse r^2)
        (show (4:ℝ) ≠ 0 by norm_num) t,smul_eq_mul,mul_zero,add_zero,
      pulse_square_integral ht (by linarith only [ht.2])]
  ring

theorem solid_moment :
    volumeWork 0 1 1 (fun t X => (2-t)/4 * unitPulse (t-X)^2) = 32/495 := by
  rw [← weighted_square_integral,volumeWork]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  dsimp only
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun r => unitPulse r^2) t,sub_zero,
      pulse_square_integral ht (sub_nonpos.mpr ht.2)]

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.pulse_mean
#print axioms Kasumi.Antiplane.slip_moment
#print axioms Kasumi.Antiplane.pulse_square_integral
#print axioms Kasumi.Antiplane.weighted_square_integral
#print axioms Kasumi.Antiplane.reflected_moment
#print axioms Kasumi.Antiplane.solid_moment
