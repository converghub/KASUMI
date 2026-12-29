import ImpactBathState

/-! A material interface in the transverse direction. Both traces are
evaluated at the same physical height, using opposite strip boundaries.
The heat flux jump equals the work of the common shear traction. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled PhaseAffine

def jointNormal : Vec := ![0,1,0]

def joint (d : Setup) (a : Fluid) (u : ℝ) (i : Bool) (z : X) : Contact.Face where
  n := jointNormal
  w := 0
  L := Seam.state (wet d a u false i) (lip false z)
  R := Seam.state (wet d a u true i) (lip true z)
  γ := 0
  κ := 0
  β := d.ν * a.ρ * d.α / (2 * d.V)
  tangentialDiv := 0

variable (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (z : X)

theorem lip_time : lip b z 0 = z 0 := rfl

theorem lip_velocity :
    (Seam.state (wet d a u b i) (lip b z)).v =
      axial u (sign b * d.V + sign i * drift d (z 0)) := by
  simp only [Seam.state,wet,lateral,lip_eq,lip_time,mul_zero,zero_add]

theorem lip_flux :
    dot jointNormal (Seam.state (wet d a u b i) (lip b z)).q =
      a.ρ * (sign b * jointRate d) := by
  simp [Seam.state,wet,fluidFlux,lip_eq,dot,jointNormal,Fin.sum_univ_three]

theorem lip_traction :
    Contact.traction jointNormal (Seam.state (wet d a u b i) (lip b z)) =
      ![0,-a.p,d.ν * a.ρ * d.α] := by
  funext j
  simp only [Contact.traction,Seam.state,dot,Fin.sum_univ_three,wet_stress]
  fin_cases j <;> simp +decide [jointNormal,sym,shearEntry]
  ring

theorem lip_mass :
    Contact.mass jointNormal 0 (Seam.state (wet d a u b i) (lip b z)) = 0 := by
  simp [Contact.mass,lip_velocity,dot,Fin.sum_univ_three,jointNormal,axial]

theorem lip_energy :
    Contact.energy jointNormal 0 (Seam.state (wet d a u b i) (lip b z)) =
      -(d.ν * a.ρ * d.α) * (sign i * drift d (z 0)) := by
  rw [Contact.energy,lip_mass,lip_flux,lip_traction,lip_velocity]
  simp [dot,Fin.sum_univ_three,axial,jointRate]
  ring

theorem joint_friction : 0 < (joint d a u i z).β :=
  div_pos (mul_pos (mul_pos d.viscosity a.density) d.shear) (mul_pos zero_lt_two d.slip)

theorem joint_law : Contact.Law (joint d a u i z) := by
  refine ⟨?_,a.density,a.density,le_rfl,(joint_friction d a u i z).le,?_,?_,?_,?_,?_⟩
  · simp [joint,dot,jointNormal,Fin.sum_univ_three]
  · simp [joint,lip_velocity,dot,Fin.sum_univ_three,jointNormal,axial]
  · simp [joint,lip_velocity,dot,Fin.sum_univ_three,jointNormal,axial]
  · intro j
    simp [joint,Contact.momentum,lip_mass,lip_traction]
  · intro j
    simp only [joint,lip_traction,lip_velocity]
    fin_cases j <;> simp [dot,Fin.sum_univ_three,jointNormal,axial,sign]
    rw [← two_mul,div_mul_cancel₀ _ (mul_pos zero_lt_two d.slip).ne']
  · simp [joint,lip_energy,Contact.storage,Contact.rim]

theorem joint_heat :
    Contact.slip (joint d a u i z) = 2 * a.ρ * jointRate d := by
  rw [← (Contact.balance (joint_law d a u i z)).1]
  simp [Contact.source,joint,lip_flux,sign]
  ring

theorem joint_temp :
    (wet d a u b i).θ (lip b z) = 3 * baseTemp a := by
  simp [wet,factor,lip_eq,mul_comm]

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.lip_time
#print axioms Kasumi.Impact.Film.lip_velocity
#print axioms Kasumi.Impact.Film.lip_flux
#print axioms Kasumi.Impact.Film.lip_traction
#print axioms Kasumi.Impact.Film.lip_mass
#print axioms Kasumi.Impact.Film.lip_energy
#print axioms Kasumi.Impact.Film.joint_friction
#print axioms Kasumi.Impact.Film.joint_law
#print axioms Kasumi.Impact.Film.joint_heat
#print axioms Kasumi.Impact.Film.joint_temp
