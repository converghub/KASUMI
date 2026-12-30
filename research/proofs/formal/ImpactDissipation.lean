import ImpactChannel

/-! Two unit strips meet along y = 0. The chart coordinate z 2 runs from
0 to 1 in each. A pair of interpenetrating constituents shares the same
normal motion. Shear, slip, and the transverse drift are independent. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled

structure Setup where
  start : ℝ
  α : ℝ
  V : ℝ
  W : ℝ
  ν : ℝ
  rate : ℝ
  coeff : ℝ
  shear : 0 < α
  slip : 0 < V
  drift : 0 < W
  viscosity : 0 < ν
  strain : 0 < rate
  damping : 0 < coeff

def sign (i : Bool) : ℝ := if i then 1 else -1

def y (upper : Bool) (z : X) := z 2 + if upper then 0 else (-1 : ℝ)

def point (z : X) (v : ℝ) : X := ![z 0,z 1,v,z 3]

def lip (upper : Bool) (z : X) := point z (if upper then 0 else 1)

def drift (d : Setup) (t : ℝ) := d.W * Real.exp (d.start - t)

def lateral (d : Setup) (upper i : Bool) (z : X) :=
  d.α * y upper z + sign upper * d.V + sign i * drift d (z 0)

def fluidRate (d : Setup) := d.ν * d.α^2
def jointRate (d : Setup) := d.ν * d.α * d.V
def solidRate (d : Setup) := d.coeff * d.rate^2
def rising (d : Setup) (t : ℝ) := solidRate d * (t - d.start)
def fluidFlux (d : Setup) (upper : Bool) (z : X) :=
  (fluidRate d + drift d (z 0)^2) * y upper z + sign upper * jointRate d

/-- Only the traces normal to x enter the longitudinal waves. -/
structure Profile (B : Body) (ρ u p : ℝ) (w : Scalar) : Prop where
  density : ∀ z, B.ρ z = ρ
  velocity : ∀ z, B.v z = axial u (w z)
  normal : ∀ z i, stress B z i 0 = -p * axis i
  insulated : ∀ z, B.q z 0 = 0

def mirror (b : Body) : Mixture Bool where
  phase := fun _ => b
  resistance := fun _ _ _ => 0
  exchange := fun _ _ _ => 0

theorem lip_eq (b : Bool) (z : X) : y b (lip b z) = 0 := by
  cases b <;> simp [lip,y,point]

theorem drift_pos (d : Setup) (t : ℝ) : 0 < drift d t :=
  mul_pos d.drift (Real.exp_pos _)

theorem fluid_pos (d : Setup) : 0 < fluidRate d :=
  mul_pos d.viscosity (sq_pos_of_pos d.shear)

theorem joint_pos (d : Setup) : 0 < jointRate d :=
  mul_pos (mul_pos d.viscosity d.shear) d.slip

theorem solid_pos (d : Setup) : 0 < solidRate d :=
  mul_pos d.damping (sq_pos_of_pos d.strain)

theorem mirror_system {b : Body} {z : X} (h : Equations b z 0 0) :
    System (mirror b) z := by
  have p : PhaseDrag.Law (fun _ _ : Bool => 0) := ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩
  refine ⟨p,p,fun i => ?_⟩
  have e : resistance (mirror b) z i = 0 := by
    funext j
    simp [resistance,PhaseDrag.force,PhaseDrag.lap,mirror]
  rw [e]
  simpa [energySource,PhaseDrag.lap,mirror] using h

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.lip_eq
#print axioms Kasumi.Impact.Film.drift_pos
#print axioms Kasumi.Impact.Film.fluid_pos
#print axioms Kasumi.Impact.Film.joint_pos
#print axioms Kasumi.Impact.Film.solid_pos
#print axioms Kasumi.Impact.Film.mirror_system
