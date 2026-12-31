import GeneralBulkFlux

/-! Thermal energy follows from mass, momentum, total energy, the Piola
constraint and conservative deformation transport. The residual formula
also applies to regular fields violating any of those equations. -/
noncomputable section
namespace Kasumi.General.Bulk
open Coupled Finset

theorem quadratic_diff (G : ℝ) (F : Mat) :
    DifferentiableAt ℝ (fun A => G / 2 * contract A A) F := by
  unfold contract
  apply DifferentiableAt.const_mul
  exact DifferentiableAt.sum fun i _ => DifferentiableAt.sum fun a _ => by fun_prop

theorem gradient_quadratic (G : ℝ) (F : Mat) :
    gradient (fun A => G / 2 * contract A A) F = fun i a => G * F i a := by
  funext i a
  let U := matrixUnit i a
  have h (j b : Axis) :
      HasDerivAt (fun s : ℝ => (F + s • U) j b) (U j b) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (U j b)).const_add (F j b))
  have d := (HasDerivAt.sum (u := univ) fun j _ =>
    HasDerivAt.sum (u := univ) fun b _ => (h j b).mul (h j b)).const_mul (G/2)
  have a₀ := (quadratic_diff G F).hasFDerivAt.hasLineDerivAt U
  unfold gradient
  rw [HasDerivAt.unique a₀ d]
  simp [U, matrixUnit, Pi.single_apply, ite_apply, mul_ite, ite_mul, sum_add_distrib, ← ite_sum_zero]
  ring

namespace Field
variable {b : Field} {z : X}

theorem total_rate (h : b.Regular z) (k : Slot) :
    dx k (b.total k) z = dx k (b.thermal k) z +
      dx k (b.mass k) z * (b.W (b.F z) - b.kinetic z) +
      b.mass k z * contract (gradient b.W (b.F z)) (b.dF k z) +
      (∑ i, dx k (b.momentum i k) z * b.v z i) -
      ∑ i, b.traction i k z * b.dv k z i := by
  have p := HasDerivAt.sum (u := univ) fun i _ =>
    (along (h.p i k) k).mul (along (h.velocity i) k)
  have d := ((along (h.u k) k).add ((along (h.m k) k).mul
    ((stored_rate h k).sub (kinetic_rate h k)))).add p
  rw [(along (total_diff h k) k).unique d]
  simp only [ray_zero, sum_add_distrib]
  have a : (∑ i, b.momentum i k z * dx k (fun x => b.v x i) z) =
      b.mass k z * dot (b.v z) (b.dv k z) - ∑ i, b.traction i k z * b.dv k z i := by
    simp only [momentum, dot, dv, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [a]
  ring

theorem advect_power (b : Field) (z : X) (P : Mat) :
    (∑ k, b.mass k z * contract P (b.dF k z)) = contract P (b.advect z) := by
  simp only [contract, advect, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  ring

theorem traction_power (b : Field) (z : X) :
    (∑ k, ∑ i, b.traction i k z * b.dv k z i) = contract (b.stress z) (b.grad z) := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp [traction, dv, grad]

theorem transport (h : b.Regular z) :
    divergence b.total z = divergence b.thermal z +
      divergence b.mass z * (b.W (b.F z) - b.kinetic z) +
      contract (gradient b.W (b.F z)) (b.advect z) +
      (∑ i, divergence (b.momentum i) z * b.v z i) -
      contract (b.stress z) (b.grad z) := by
  unfold divergence
  simp only [total_rate h, sum_sub_distrib, sum_add_distrib, advect_power, traction_power]
  rw [sum_comm (f := fun k i => dx k (b.momentum i k) z * b.v z i)]
  simp only [sum_mul]

end Field

structure Point where
  field : Field
  site : X
  force : V
  energyInput : ℝ

namespace Point

variable (p : Point)

def velocity := p.field.v p.site
def thermalRate := divergence p.field.thermal p.site
def compression := p.field.compression p.site
def viscous := p.field.viscous p.site
abbrev Regular := p.field.Regular p.site

structure Laws : Prop where
  regular : p.Regular
  density : 0 < p.field.ρ p.site
  mass : divergence p.field.mass p.site = 0
  momentum : ∀ i, divergence (p.field.momentum i) p.site = p.force i
  energy : divergence p.field.total p.site = p.energyInput
  piola : ∀ a, divergence (p.field.column a) p.site = 0
  evolution : ∀ i a, divergence (p.field.evolution i a) p.site = 0

/-- The mass correction and the Piola correction are needed even when
the nine evolution residuals vanish. -/
def deformationResidual : Mat := fun i a =>
  divergence (p.field.evolution i a) p.site +
    divergence (p.field.column a) p.site * p.velocity i -
    divergence p.field.mass p.site * p.field.F p.site i a

def defect :=
  divergence p.field.total p.site - p.energyInput -
    dot p.velocity (fun i => divergence (p.field.momentum i) p.site - p.force i) +
    (p.field.kinetic p.site - p.field.W (p.field.F p.site)) * divergence p.field.mass p.site -
    contract (gradient p.field.W (p.field.F p.site)) p.deformationResidual

variable {p}

theorem deformation_rate (h : p.Regular) (i a : Axis) :
    p.deformationResidual i a = p.field.advect p.site i a -
      p.field.ρ p.site * stretch (p.field.grad p.site) (p.field.F p.site) i a := by
  rw [deformationResidual, Field.piola_transport h, velocity]
  ring

theorem residual (h : p.Regular) :
    p.thermalRate = p.compression + p.viscous + p.energyInput -
      dot p.velocity p.force + p.defect := by
  have he :
      contract (gradient p.field.W (p.field.F p.site)) p.deformationResidual =
        contract (gradient p.field.W (p.field.F p.site)) (p.field.advect p.site) -
        p.field.ρ p.site * contract (gradient p.field.W (p.field.F p.site))
          (stretch (p.field.grad p.site) (p.field.F p.site)) := by
    simp only [contract, deformation_rate h, mul_sub, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    ring
  rw [defect, Field.transport h, Field.stress_power, he]
  simp only [dot, velocity, compression, viscous, thermalRate, mul_sub, sum_sub_distrib,
    mul_comm (p.field.v p.site _) (divergence _ _)]
  ring

theorem defect_zero (h : p.Laws) : p.defect = 0 := by
  simp [defect, deformationResidual, h.mass, h.momentum, h.energy, h.piola, h.evolution,
    contract, dot]

theorem heat (h : p.Laws) :
    p.thermalRate = p.compression + p.viscous + p.energyInput - dot p.velocity p.force := by
  rw [residual h.regular, defect_zero h, add_zero]

theorem laws_of_heat (h : p.Regular) (hd : 0 < p.field.ρ p.site)
    (hm : divergence p.field.mass p.site = 0)
    (hp : ∀ i, divergence (p.field.momentum i) p.site = p.force i)
    (hb : ∀ a, divergence (p.field.column a) p.site = 0)
    (ha : ∀ i a, p.field.advect p.site i a =
      p.field.ρ p.site * stretch (p.field.grad p.site) (p.field.F p.site) i a)
    (ht : p.thermalRate = p.compression + p.viscous + p.energyInput - dot p.velocity p.force) :
    p.Laws := by
  have hf (i a : Axis) : divergence (p.field.evolution i a) p.site = 0 := by
    rw [Field.piola_transport h, hm, hb, ha]
    ring
  refine ⟨h, hd, hm, hp, ?_, hb, hf⟩
  have hz : p.defect = 0 := by
    exact add_eq_left.mp ((residual h).symm.trans ht)
  simpa [defect, deformationResidual, hm, hp, hb, hf, contract, dot, sub_eq_zero] using hz

end Point
end Kasumi.General.Bulk
#print axioms Kasumi.General.Bulk.quadratic_diff
#print axioms Kasumi.General.Bulk.gradient_quadratic
#print axioms Kasumi.General.Bulk.Field.total_rate
#print axioms Kasumi.General.Bulk.Field.advect_power
#print axioms Kasumi.General.Bulk.Field.traction_power
#print axioms Kasumi.General.Bulk.Field.transport
#print axioms Kasumi.General.Bulk.Point.deformation_rate
#print axioms Kasumi.General.Bulk.Point.residual
#print axioms Kasumi.General.Bulk.Point.defect_zero
#print axioms Kasumi.General.Bulk.Point.heat
#print axioms Kasumi.General.Bulk.Point.laws_of_heat
