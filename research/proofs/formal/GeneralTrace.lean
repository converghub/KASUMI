import GeneralDistribution
import GeneralBulk
import GeneralFace

/-! Traces come directly from the currents entering the distribution. -/
noncomputable section
namespace Kasumi.General
open Coupled Finset

def traceAt (b : Bulk.Field) (x : X) (s : ℝ) : Face.Trace :=
  ⟨b.ρ x, b.v x, b.e x, b.W (b.F x), s, b.stress x, b.q x⟩

variable (b : Bulk.Field) (x : X) (s : ℝ) (n : Vec) (w : ℝ)

theorem normal_mass :
    normalFlux b.mass x n w = (traceAt b x s).massFlux n w := by
  rw [normalFlux, Fin.sum_univ_succ]
  simp only [Bulk.Field.mass, Fin.cases_zero, Fin.cases_succ, Face.Trace.massFlux,
    traceAt, Face.dot, mul_add, mul_sum, sub_eq_add_neg, mul_one, neg_mul, mul_neg]
  rw [add_comm]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · ring

theorem normal_traction (i : Axis) :
    normalFlux (b.traction i) x n w = (traceAt b x s).traction n i := by
  rw [normalFlux, Fin.sum_univ_succ]
  simp [Bulk.Field.traction, traceAt, Face.Trace.traction, Face.dot, mul_comm]

theorem normal_momentum (i : Axis) :
    normalFlux (b.momentum i) x n w = (traceAt b x s).momentumFlux n w i := by
  rw [Face.Trace.momentumFlux, ← normal_mass, ← normal_traction b x s n w]
  simp only [normalFlux, Bulk.Field.momentum, mul_sub, sum_sub_distrib, mul_assoc,
    sum_mul, traceAt]

theorem normal_thermal :
    normalFlux b.thermal x n w = (traceAt b x s).thermalFlux n w := by
  rw [Face.Trace.thermalFlux, ← normal_mass]
  have h : (∑ k : Slot, Fin.cases (-w) n k * Fin.cases 0 (b.q x) k) =
      Face.dot (b.q x) n := by
    rw [Fin.sum_univ_succ]
    simp [Face.dot, mul_comm]
  simp only [normalFlux, Bulk.Field.thermal, mul_add, sum_add_distrib, sum_mul,
    mul_assoc, traceAt, h]

theorem normal_energy :
    normalFlux b.total x n w = (traceAt b x s).energyFlux n w := by
  have ht : normalFlux b.total x n w = normalFlux b.thermal x n w +
      normalFlux b.mass x n w * (b.W (b.F x) + b.kinetic x) -
      ∑ i, normalFlux (b.traction i) x n w * b.v x i := by
    simp only [normalFlux, Bulk.Field.total_flux, mul_sub, mul_add, mul_sum, sum_sub_distrib,
      sum_add_distrib, sum_mul, mul_assoc]
    rw [sum_comm (f := fun k i => Fin.cases (-w) n k * (b.traction i k x * b.v x i))]
  rw [ht, normal_thermal b x s, normal_mass b x s]
  simp only [normal_traction b x s, Face.Trace.thermalFlux, Face.Trace.energyFlux, Face.dot,
    Bulk.Field.kinetic, traceAt, pow_two]
  ring

theorem normal_piola (a : Axis) :
    normalFlux (b.column a) x n w = b.ρ x * ∑ i, n i * b.F x i a := by
  rw [normalFlux, Fin.sum_univ_succ]
  simp only [Bulk.Field.column, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem normal_evolution (i a : Axis) :
    normalFlux (b.evolution i a) x n w =
      normalFlux b.mass x n w * b.F x i a - normalFlux (b.column a) x n w * b.v x i := by
  simp only [normalFlux, Bulk.Field.evolution, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]

end Kasumi.General
#print axioms Kasumi.General.normal_mass
#print axioms Kasumi.General.normal_traction
#print axioms Kasumi.General.normal_momentum
#print axioms Kasumi.General.normal_thermal
#print axioms Kasumi.General.normal_energy
#print axioms Kasumi.General.normal_piola
#print axioms Kasumi.General.normal_evolution
