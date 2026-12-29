import ImpactSurfaceStress

/-! Force and power in the bulk jump laws are exactly the two surface currents paired with one ambient test. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {S : Sheet} (E : Energy S)
def force (y : Vec) (i : Axis) := -(potential E y) * conormal S y i
def power (y : Vec) := -(potential E y) * d 0 S.h y

theorem force_deriv (i : Axis) (y : Vec) :
    force E y i = -div (momentumFlow E i) y := by rw [momentum_div,force,neg_mul]

theorem power_deriv (y : Vec) :
    power E y = -div (energyFlow E) y := by rw [energy_div,power,neg_mul]

theorem thin_mass (i : Axis) (y : Vec) : momentumFlow E i 0 y = 0 := by
  by_cases hi : i = S.k
  · subst i
    simp [momentum_axis,E.staticEnergy]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  rw [momentum_other]
  simp [stress,E.staticEnergy,Ne.symm (Fin.succ_ne_zero j)]

theorem energy_store (y : Vec) : energyFlow E 0 y = E.L y := by
  simp [energyFlow,stress,E.staticEnergy]

theorem force_work (i : Axis) {φ : Scalar} (hp : Test φ) :
    pairing S (momentumFlow E i) φ = area (graph S) (fun y => force E y i) φ := by
  simp only [charge S (momentum_regular E i) hp,area,force_deriv,neg_mul,integral_neg]

theorem power_work {φ : Scalar} (hp : Test φ) :
    pairing S (energyFlow E) φ = area (graph S) (power E) φ := by
  rw [energyFlow,charge S (stress_smooth E 0) hp]
  simp only [area,power_deriv,energyFlow,neg_mul,integral_neg]

theorem force_isotropic (σ : ℝ) (y : Vec) :
    force (isotropic S σ) y =
      jacobian S y • Interface.capillary (unitNormal S y) σ (curvature S y) := by
  funext i
  rw [force,curvature_force,Pi.smul_apply,smul_eq_mul,Interface.capillary,unitNormal]
  have := (jacobian_pos S y).ne'
  field_simp
  ring

theorem power_isotropic (σ : ℝ) (y : Vec) :
    power (isotropic S σ) y =
      jacobian S y * Interface.surfacePower (velocity S y) σ (curvature S y) := by
  rw [power,curvature_force,Interface.surfacePower,velocity]
  have := (jacobian_pos S y).ne'
  field_simp
  ring

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.force_deriv
#print axioms Kasumi.Impact.Atlas.Surface.power_deriv
#print axioms Kasumi.Impact.Atlas.Surface.thin_mass
#print axioms Kasumi.Impact.Atlas.Surface.energy_store
#print axioms Kasumi.Impact.Atlas.Surface.force_work
#print axioms Kasumi.Impact.Atlas.Surface.power_work
#print axioms Kasumi.Impact.Atlas.Surface.force_isotropic
#print axioms Kasumi.Impact.Atlas.Surface.power_isotropic
