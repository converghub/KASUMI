import material_stress
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Kasumi.FreeBoundary.Material.Pulse
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Real
variable {n t z : ℝ}

def cut (z : ℝ) := (1 - (z+1)^2)^2
def cutD (z : ℝ) := -4 * (z+1) * (1 - (z+1)^2)
def cutDD (z : ℝ) := 12 * (z+1)^2 - 4
def mode (n z : ℝ) := cut z * cos (n*(z+1))
def modeD (n z : ℝ) := cutD z * cos (n*(z+1)) - n * cut z * sin (n*(z+1))
def remD (n z : ℝ) := cutDD z * cos (n*(z+1)) - 2*n*cutD z * sin (n*(z+1))
def modeDD (n z : ℝ) := remD n z - n^2 * mode n z
def env (n t : ℝ) := exp (n*(t-1))
def gain (n t : ℝ) := t^2 * env n t / n^2
def gainD (n t : ℝ) := (2*t+n*t^2) * env n t / n^2
def gainDD (n t : ℝ) := (2+4*n*t+n^2*t^2) * env n t / n^2
def shift (n t z : ℝ) := gain n t * mode n z
def speed (n t z : ℝ) := gainD n t * mode n z
def accel (n t z : ℝ) := gainDD n t * mode n z
def slope (n t z : ℝ) := gain n t * modeD n z
def curve (n t z : ℝ) := gain n t * modeDD n z

/-- Exact components of the body force per reference volume, in directions
two and three. The elastic shear coefficient is 2/3 and mass density 128/9. -/
def forceY (n t z : ℝ) := 128/9*(accel n t z + curve n t z) -
  8/3*(slope n t z)^2 * curve n t z
def forceZ (n t z : ℝ) := -(16/9) * slope n t z * curve n t z

theorem centre (n : ℝ) : speed n 1 (-1) = (2+n)/n^2 := by
  simp [speed,gainD,mode,cut,env,add_comm]

end Kasumi.FreeBoundary.Material.Pulse
end
#print axioms Kasumi.FreeBoundary.Material.Pulse.centre
