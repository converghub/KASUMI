import echo_energy

/-! Identify the characteristic ledger with the physical kinetic and
stored energy integrated over the solid and compressed fluid. The
stationary material ahead of the shock carries no energy. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory Kasumi.Bath

def solidDensity (w : Signal) (t x : ℝ) :=
  (vel w t x)^2/2 + (stress w t x)^2/2

def fluidDensity (w : Signal) (t x : ℝ) :=
  (vel w t x)^2/2 + highStored (1/2) (offset + stress w t x)

theorem density_shift (w : Signal) (t x : ℝ) :
    fluidDensity w t x = solidDensity w t x + offset^2/6 := by
  unfold fluidDensity solidDensity highStored transition
  ring

theorem density_coordinates (w : Signal) (t x : ℝ) :
    solidDensity w t x = kineticScale * ((inc w t x)^2 + (ret w t x)^2) := by
  unfold solidDensity kineticScale vel stress velocity load
  ring

theorem solid_density_cont (w : Signal) (t : ℝ) : Continuous (solidDensity w t) := by
  have hv : Continuous (vel w t) := (local_cont w).1.comp (continuous_const.prodMk continuous_id)
  have hp : Continuous (stress w t) := (local_cont w).2.comp (continuous_const.prodMk continuous_id)
  exact ((hv.pow 2).div_const _).add ((hp.pow 2).div_const _)

theorem normal_inventory (w : Signal) (L t : ℝ) :
    normalE w L t = (∫ x in -L..0, solidDensity w t x) +
      ∫ x in (0:ℝ)..front w t, fluidDensity w t x := by
  have hs := solid_density_cont w t
  have hi : Continuous (fun x => (inc w t x)^2) :=
    (w.cont.comp (continuous_const.sub continuous_id)).pow 2
  have hr : Continuous (fun x => (ret w t x)^2) :=
    (((echo_cont w).comp (foot_cont w (by norm_num : (0:ℝ) ≤ 2))).comp
      (continuous_const.add continuous_id)).pow 2
  simp_rw [density_shift]
  rw [intervalIntegral.integral_add (hs.intervalIntegrable _ _) intervalIntegrable_const,
    ← add_assoc,intervalIntegral.integral_add_adjacent_intervals
      (hs.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm (front w t)]
  simp_rw [density_coordinates]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi.intervalIntegrable _ _)
    (hr.intervalIntegrable _ _)]
  have hf := intervalIntegral.integral_comp_sub_left
    (a := -L) (b := front w t) (fun s => (w.a s)^2) t
  have hb := intervalIntegral.integral_comp_add_left
    (a := -L) (b := front w t) (fun s => (echo (w.a (foot w 2 s)))^2) t
  rw [incident_front,sub_neg_eq_add] at hf
  rw [← sub_eq_add_neg] at hb
  unfold inc ret normalE
  rw [hf,hb]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.density_shift
#print axioms Kasumi.Echo.density_coordinates
#print axioms Kasumi.Echo.solid_density_cont
#print axioms Kasumi.Echo.normal_inventory
