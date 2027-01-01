import release_medium
import transmission_test
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Centered water rarefaction, parametrised by the fourth root r
of pressure. Derivatives of the conserved densities and their fluxes
are with respect to r, not time. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def fluid (a r : ℝ) : Trace := ⟨water,r^4,a + Real.sqrt 2*r⟩
def soundRay (r : ℝ) := r^3 / Real.sqrt 2
def densitySlope (w : Mix) (a r : ℝ) :=
  w.strain * (-2/r^3) + w.force * (4*Real.sqrt 2) +
    w.power * (2*r + 4*(a+Real.sqrt 2*r)*Real.sqrt 2)
def fluxSlope (w : Mix) (a r : ℝ) :=
  -w.strain*Real.sqrt 2 + w.force*(4*r^3) +
    w.power*(4*r^3*(a+Real.sqrt 2*r) + r^4*Real.sqrt 2)

theorem fluid_J {r : ℝ} (hr : 1 ≤ r) : J water (r^4) = 1/r^2 := by
  have h := stretch_spec water (one_le_pow₀ hr (n := 4))
  have hp := zero_lt_one.trans_le hr
  apply (falling water).injOn h.1 ⟨by positivity,
    (div_le_iff₀ (by positivity)).mpr (by simpa using one_le_pow₀ hr (n := 2))⟩
  rw [h.2]
  simp [water,pressure]
  ring

theorem ray_speed {r : ℝ} (hr : 1 ≤ r) : soundRay r = cw (J water (r^4)) := by
  have hp := zero_lt_one.trans_le hr
  rw [fluid_J hr,cw,soundRay,← Real.sqrt_sq (show 0 ≤ r^3 by positivity),
    ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

theorem ray_order : StrictMono soundRay := by
  intro a b hab
  exact div_lt_div_of_pos_right (Odd.strictMono_pow (by decide : Odd 3) hab) (by positivity)

theorem speeds_match (w : Mix) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    fluxSlope w a r = soundRay r*densitySlope w a r := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold fluxSlope soundRay densitySlope
  field_simp
  ring_nf
  simp only [h]
  ring

def densityValue (w : Mix) (a r : ℝ) :=
  w.strain*(1/r^2)+w.force*(4*(a+Real.sqrt 2*r)) +
    w.power*(r^2+2*(a+Real.sqrt 2*r)^2)

theorem density_agrees (w : Mix) (a : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    densityValue w a r = value w (fluid a r) := by
  simp only [densityValue,value,fluid,stretch,energy,momentum,fluid_J hr,stored,
    show water.rho = 4 from rfl,show water.mu = 0 from rfl,one_div_one_div]
  ring

theorem density_gradient (w : Mix) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (densityValue w a) (densitySlope w a r) r := by
  have h := hasDerivAt_id' r
  have v := (h.const_mul (Real.sqrt 2)).const_add a
  apply (((((hasDerivAt_const r (1:ℝ)).div (h.pow 2) (by dsimp; positivity)).const_mul
    w.strain).add ((v.const_mul 4).const_mul w.force)).add
    (((h.pow 2).add ((v.pow 2).const_mul 2)).const_mul w.power)).congr_deriv
  dsimp [densitySlope]
  field_simp
  ring

theorem flux_gradient (w : Mix) (a r : ℝ) :
    HasDerivAt (fun k => flux w (fluid a k)) (fluxSlope w a r) r := by
  have h := hasDerivAt_id' r
  have v := (h.const_mul (Real.sqrt 2)).const_add a
  apply (((v.const_mul (-w.strain)).add ((h.pow 4).const_mul w.force)).add
    (((h.pow 4).mul v).const_mul w.power)).congr_deriv
  dsimp [fluxSlope]
  ring

theorem density_change (w : Mix) (a : ℝ) {l h : ℝ} (hl : 1 < l) (hh : l ≤ h) :
    (∫ r in l..h, densitySlope w a r) = value w (fluid a h) - value w (fluid a l) := by
  have hp : ∀ r ∈ Icc l h, 0 < r := fun _ hr => (zero_lt_one.trans hl).trans_le hr.1
  have hc : ContinuousOn (densitySlope w a) (Icc l h) := by
    intro r hr
    have := hp r hr
    apply ContinuousAt.continuousWithinAt
    unfold densitySlope
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := densityValue w a) (fun r hr => density_gradient w a
      (hp r (by rwa [uIcc_of_le hh] at hr))) (hc.intervalIntegrable_of_Icc hh),
    density_agrees w a (hl.le.trans hh),density_agrees w a hl.le]

end Kasumi.Release
end
#print axioms Kasumi.Release.fluid_J
#print axioms Kasumi.Release.ray_speed
#print axioms Kasumi.Release.ray_order
#print axioms Kasumi.Release.speeds_match
#print axioms Kasumi.Release.density_agrees
#print axioms Kasumi.Release.density_gradient
#print axioms Kasumi.Release.flux_gradient
#print axioms Kasumi.Release.density_change
