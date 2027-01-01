import material_transition
import material_identify
import material_loss
import material_compatible

noncomputable section
namespace Kasumi.FreeBoundary.Material.Record

def axial : ℝ := 6
def lateral : ℝ := 1
def stiffness : ℝ := 2/3
def pressure : ℝ := 1
def step : ℝ := 1/8
def probe : ℝ := 1/16
def noise : ℝ := 0
def frequency : ℝ := 8192
def minimum : ℝ := -128/9
def well_squared : ℝ := 16
def fluid_pressure : ℝ := 1/4
def normal_difference : ℝ := 1/288
def quartic_difference : ℝ := 1/576
def position_error : ℝ := 1/4
def gradient_error : ℝ := 4
def plus : ℝ := -101/96
def minus : ℝ := -559/288
def noise_threshold : ℝ := 4/9
def centre_speed : ℝ := 4097/33554432
def integrated_force_bound : ℝ := 1/32768
def ratio_lower : ℝ := 4097/1024
def pulse_pressure : ℝ := 283/108
def solid_jacobian : ℝ := 6
def fluid_jacobian : ℝ := 2
def liquid_density : ℝ := 1
def gas_density : ℝ := 1/2
def solid_pressure : ℝ := 1/36
def normal_piola : ℝ := -3/2
def solid_energy : ℝ := 431/2
def fluid_energy : ℝ := 1/2

theorem checked_material :
    0 < lateral ∧ lateral ≤ axial ∧ 0 < stiffness ∧ 0 < pressure ∧
    0 < step ∧ 0 < probe ∧ 0 ≤ noise ∧ 1 ≤ frequency ∧
    minimum = axialMinimum stiffness axial lateral ∧
    normal_difference = 4*stiffness*probe^2/3 ∧
    quartic_difference = 2*stiffness*probe^2/3 ∧
    2*lateral < axial ∧ well_squared = (axial^2-4*lateral^2)/2 ∧
    fluid_pressure = matchPressure axial lateral stiffness pressure := by
  norm_num [axial, lateral, stiffness, pressure, step, probe, noise, frequency,
    minimum, axialMinimum, normal_difference, quartic_difference, well_squared, fluid_pressure, matchPressure]

end Kasumi.FreeBoundary.Material.Record
end
#print axioms Kasumi.FreeBoundary.Material.Record.checked_material
