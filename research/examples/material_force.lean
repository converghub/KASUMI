import material_motion

/-! Mechanical energy of the same pulse, including the nonlinear elastic
density, normal load and solid body force. Only the second velocity
component is nonzero. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Pulse
open Coupled hiding elastic

def rateShear (n t z : ℝ) := gainD n t * modeD n z

def energy (n t z : ℝ) :=
  (128/9)*speed n t z ^ 2/2 + old (2/3) 1 (axial 6 1 (slope n t z))

def power (n t z : ℝ) := traction n t z 1 * speed n t z

theorem time_shear (n t z : ℝ) :
    HasDerivAt (fun r => slope n r z) (rateShear n t z) t :=
  (gain_rate n t).mul_const (modeD n z)

theorem space_speed (n t z : ℝ) :
    HasDerivAt (speed n t) (rateShear n t z) z :=
  (mode_rate n z).const_mul (gainD n t)

theorem density_rate (n t z : ℝ) :
    HasDerivAt (fun r => old (2/3) 1 (axial 6 1 (slope n r z)))
      (traction n t z 1 * rateShear n t z) t := by
  simp only [axial_well 6 1 (slope n _ z),traction_value]
  have h := time_shear n t z
  refine ((((h.pow 2).const_mul (2/3/3)).mul
    (((h.pow 2).add_const (4*1^2)).sub_const (6^2))).const_add _).congr_deriv ?_
  simp
  ring

theorem energy_balance (n t z : ℝ) :
    ∃ q, HasDerivAt (power n t) q z ∧
      HasDerivAt (fun r => energy n r z) (q + forceY n t z * speed n t z) t := by
  have h := (momentum n t z 1).mul (space_speed n t z)
  refine ⟨_,h,(((((time_accel n t z).pow 2).const_mul (128/9)).div_const 2).add
    (density_rate n t z)).congr_deriv ?_⟩
  simp
  ring

theorem boundary_power (n t z : ℝ) (hz : z = -2 ∨ z = 0) : power n t z = 0 := by
  rw [power,(boundary n t z hz).2.1,mul_zero]

end Kasumi.FreeBoundary.Material.Pulse
end
#print axioms Kasumi.FreeBoundary.Material.Pulse.time_shear
#print axioms Kasumi.FreeBoundary.Material.Pulse.space_speed
#print axioms Kasumi.FreeBoundary.Material.Pulse.density_rate
#print axioms Kasumi.FreeBoundary.Material.Pulse.energy_balance
#print axioms Kasumi.FreeBoundary.Material.Pulse.boundary_power
