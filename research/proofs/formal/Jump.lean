import Thermo

/-! Local shock coordinates. u is the inertial normal velocity and v is
a tangential velocity, D is the signed normal speed of the discontinuity.
Pressures and densities are positive. Specific entropy is in units of c_v,
up to an additive constant. -/
noncomputable section
namespace Kasumi.Jump
open Real

structure Gas where
  ρ : ℝ
  p : ℝ
  u : ℝ
  v : ℝ
  density : 0 < ρ
  pressure : 0 < p

def Gas.E (a : Gas) (γ : ℝ) := a.p / (γ - 1) + a.ρ * (a.u^2 + a.v^2) / 2
def Gas.s (a : Gas) (γ : ℝ) := log a.p - γ * log a.ρ
def Gas.j (a : Gas) (D : ℝ) := a.ρ * (a.u - D)
def Gas.mn2 (a : Gas) (γ D : ℝ) := a.ρ * (a.u - D)^2 / (γ * a.p)
def Gas.work (a : Gas) (γ D : ℝ) := (a.u-D) * a.E γ + a.p * a.u

structure RH (γ D : ℝ) (a b : Gas) : Prop where
  mass : a.j D = b.j D
  normal : a.j D * a.u + a.p = b.j D * b.u + b.p
  tangent : a.j D * a.v = b.j D * b.v
  energy : a.work γ D = b.work γ D

def ratio (γ t : ℝ) := ((γ+1)*t + (γ-1)) / ((γ-1)*t + (γ+1))
def mach (γ t : ℝ) := ((γ+1)*t + (γ-1))/(2*γ)
def entropy (γ t : ℝ) := log t - γ * log (ratio γ t)
def press (γ x : ℝ) := (2*γ*x-(γ-1))/(γ+1)

theorem density_ratio_pos {γ t : ℝ} (hg : 1 < γ) (ht : 0 < t) :
    0 < ratio γ t := by
  have u : 0 < γ-1 := sub_pos.mpr hg
  have v : 0 < γ := by linarith only [hg]
  unfold ratio
  positivity

theorem mach_press {γ x : ℝ} (hg : 1 < γ) : mach γ (press γ x) = x := by
  have h : 0 < γ := by linarith only [hg]
  unfold mach press
  field_simp

theorem press_mach {γ t : ℝ} (hg : 1 < γ) : press γ (mach γ t) = t := by
  have h : 0 < γ := by linarith only [hg]
  unfold mach press
  field_simp

end Kasumi.Jump
#print axioms Kasumi.Jump.density_ratio_pos
#print axioms Kasumi.Jump.mach_press
#print axioms Kasumi.Jump.press_mach
