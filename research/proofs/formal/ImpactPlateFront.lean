import ImpactPlateBulk

/-! The shear changes the absolute energy flux on each side of the front.
The change is common to both traces, so the moving front keeps its
longitudinal speed and the same reversible pressure work. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled

variable (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c) (b : Bool) (z : X)

include hv

theorem plate_mass_flux :
    through (mass (plate d a v b)) a.c z = -Solid.impedance a :=
  Solid.mass_flux a hv z

theorem plate_momentum_flux (i : Axis) :
    through (momentum (plate d a v b) i) a.c z =
      axial a.p (-Solid.impedance a * (d.rate * y b z)) i := by
  rw [Solid.through_momentum,plate_mass_flux d a hv,(plate_profile d a hv b).normal]
  fin_cases i <;> simp [plate,axial,axis]

theorem plate_caloric :
    -Solid.impedance a * (plate d a v b).e z =
      -Solid.impedance a * (a.e + rising d (z 0)) - a.p * v := by
  have hw := Solid.thermal_work a hv z
  rw [Solid.swept_mass a hv z] at hw
  simp only [Solid.body] at hw
  simp only [plate]
  linear_combination -hw

theorem plate_thermal_flux :
    through (thermal (plate d a v b)) a.c z =
      -Solid.impedance a * (a.e + rising d (z 0)) - a.p * v := by
  let B := plate d a v b
  change mass B 1 z * B.e z + 0 - a.c * (mass B 0 z * B.e z + 0) = _
  rw [add_zero,add_zero,←mul_assoc,←sub_mul]
  change through (mass B) a.c z * B.e z = _
  rw [plate_mass_flux d a hv,plate_caloric d a hv]

theorem plate_total_flux :
    through (total (plate d a v b)) a.c z = -Solid.impedance a *
      (a.e + rising d (z 0) + a.c^2/4 * (2*(accumulated d (z 0))^2 +
        (accumulated d (z 0))^4) + (d.rate * y b z)^2/2) := by
  rw [Solid.through_total _ _ _ rfl,plate_mass_flux d a hv,plate_stored]
  simp only [plate_momentum_flux d a hv]
  have he := plate_caloric d a hv b z
  simp only [plate] at he
  simp [kinetic,Fin.sum_univ_three,plate,axial]
  linear_combination he

theorem plate_front : JumpAt (plate d a v b) (plate d a 0 b) a.c z := by
  constructor
  · rw [plate_mass_flux d a hv,plate_mass_flux d a a.speed]
  · intro i
    rw [plate_momentum_flux d a hv,plate_momentum_flux d a a.speed]
  · rw [plate_total_flux d a hv,plate_total_flux d a a.speed]

theorem plate_heat : through (thermal (plate d a 0 b)) a.c z -
    through (thermal (plate d a v b)) a.c z = a.p * v := by
  rw [plate_thermal_flux d a a.speed,plate_thermal_flux d a hv]
  ring

omit hv

theorem plate_stress_lip (d : Setup) (a : Solid.Material) (v : ℝ) (z : X) :
    stress (plate d a v false) (lip false z) = stress (plate d a v true) (lip true z) := by
  funext i j
  rw [stress,stress,plate_grad,plate_grad]
  rfl

theorem plate_state_lip (d : Setup) (a : Solid.Material) (v : ℝ) (z : X) :
    Seam.state (plate d a v false) (lip false z) = Seam.state (plate d a v true) (lip true z) ∧
    (plate d a v false).e (lip false z) = (plate d a v true).e (lip true z) ∧
    (plate d a v false).θ (lip false z) = (plate d a v true).θ (lip true z) ∧
    (plate d a v false).F (lip false z) = (plate d a v true).F (lip true z) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  simp only [Seam.state,plate_stress_lip]
  simp only [plate,lip_eq]
  rfl

theorem plate_lip_all (d : Setup) (a : Solid.Material) (v : ℝ) (j : Channel) (k : Slot) (z : X) :
    j.flow (plate d a v false) k (lip false z) = j.flow (plate d a v true) k (lip true z) := by
  cases j <;> simp only [Channel.flow,total,kinetic,thermal,momentum,mass,traction,plate_stress_lip]
    <;> simp only [plate,lip_eq] <;> rfl

theorem plate_lip (d : Setup) (a : Solid.Material) (v : ℝ) (j : Channel) (z : X) :
    j.flow (plate d a v false) 2 (lip false z) = j.flow (plate d a v true) 2 (lip true z) :=
  plate_lip_all d a v j 2 z

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.plate_mass_flux
#print axioms Kasumi.Impact.Film.plate_momentum_flux
#print axioms Kasumi.Impact.Film.plate_caloric
#print axioms Kasumi.Impact.Film.plate_thermal_flux
#print axioms Kasumi.Impact.Film.plate_total_flux
#print axioms Kasumi.Impact.Film.plate_front
#print axioms Kasumi.Impact.Film.plate_heat
#print axioms Kasumi.Impact.Film.plate_stress_lip
#print axioms Kasumi.Impact.Film.plate_state_lip
#print axioms Kasumi.Impact.Film.plate_lip_all
#print axioms Kasumi.Impact.Film.plate_lip
