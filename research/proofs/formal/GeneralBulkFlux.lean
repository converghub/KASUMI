import CoupledBulk
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Conservative deformation currents at a regular space-time point.
The dissipative stress is a field, and stored energy needs a derivative
only at the attained deformation. Neither law is selected by a phase tag. -/
noncomputable section
namespace Kasumi.General.Bulk
open Coupled Finset

abbrev V := Fin 3 → ℝ

def dot (u v : V) : ℝ := ∑ i, u i * v i

def matrixUnit (i a : Axis) : Mat := Pi.single i (Pi.single a 1)

theorem matrix_expansion (B : Mat) :
    ∑ i, ∑ a, B i a • matrixUnit i a = B := by
  funext j b
  simp [sum_apply, matrixUnit, Pi.single_apply, ite_apply, mul_ite]

def gradient (W : Mat → ℝ) (F : Mat) : Mat :=
  fun i a => fderiv ℝ W F (matrixUnit i a)

theorem gradient_apply (W : Mat → ℝ) (F B : Mat) :
    fderiv ℝ W F B = contract (gradient W F) B := by
  conv_lhs => arg 2; rw [← matrix_expansion B]
  simp only [contract, gradient, map_sum, map_smul, smul_eq_mul, mul_comm (B _ _)]

structure Field where
  ρ : Scalar
  v : X → V
  e : Scalar
  pressure : Scalar
  q : X → V
  F : X → Mat
  W : Mat → ℝ
  τ : X → Mat

namespace Field

variable (b : Field)

def grad (z : X) : Mat := fun i j => dx j.succ (fun x => b.v x i) z
def stress (z : X) : Mat := fun i j =>
  (if i = j then -b.pressure z else 0) + b.τ z i j +
  b.ρ z * elastic (gradient b.W (b.F z)) (b.F z) i j
def compression (z : X) := -b.pressure z * trace (b.grad z)
def viscous (z : X) := contract (b.τ z) (b.grad z)

def mass : Current := fun k x => b.ρ x * Fin.cases 1 (b.v x) k
def traction (i : Axis) : Current := fun k x => Fin.cases 0 (b.stress x i) k
def momentum (i : Axis) : Current := fun k x => b.mass k x * b.v x i - b.traction i k x
def thermal : Current := fun k x => b.mass k x * b.e x + Fin.cases 0 (b.q x) k
def kinetic (x : X) := (∑ i, (b.v x i)^2) / 2
def total : Current := fun k x =>
  b.thermal k x + b.mass k x * (b.W (b.F x) - b.kinetic x) +
    ∑ i, b.momentum i k x * b.v x i

/-- The three spatial Piola currents have zero time component. -/
def column (a : Axis) : Current :=
  fun k x => Fin.cases 0 (fun j => b.ρ x * b.F x j a) k

def evolution (i a : Axis) : Current :=
  fun k x => b.mass k x * b.F x i a - b.column a k x * b.v x i

def dF (k : Slot) (z : X) : Mat := fun i a => dx k (fun x => b.F x i a) z
def dv (k : Slot) (z : X) : V := fun i => dx k (fun x => b.v x i) z
def advect (z : X) : Mat := fun i a => ∑ k, b.mass k z * b.dF k z i a

theorem total_flux (k : Slot) (x : X) :
    b.total k x = b.thermal k x + b.mass k x * (b.W (b.F x) + b.kinetic x) -
      ∑ i, b.traction i k x * b.v x i := by
  simp only [total, momentum, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, kinetic, pow_two]
  ring

theorem stress_power (z : X) :
    contract (b.stress z) (b.grad z) = b.compression z + b.viscous z +
      b.ρ z * contract (gradient b.W (b.F z)) (stretch (b.grad z) (b.F z)) := by
  rw [elastic_power]
  simp only [contract, stress, compression, viscous, trace, add_mul, sum_add_distrib,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_assoc, ← mul_sum]

structure Regular (z : X) : Prop where
  potential : DifferentiableAt ℝ b.W (b.F z)
  velocity : ∀ i, DifferentiableAt ℝ (fun x => b.v x i) z
  deform : ∀ i a, DifferentiableAt ℝ (fun x => b.F x i a) z
  m : ∀ k, DifferentiableAt ℝ (b.mass k) z
  p : ∀ i k, DifferentiableAt ℝ (b.momentum i k) z
  u : ∀ k, DifferentiableAt ℝ (b.thermal k) z

variable {b} {z : X}

theorem deformation_diff (h : b.Regular z) :
    DifferentiableAt ℝ b.F z :=
  differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (h.deform i)

theorem stored_rate (h : b.Regular z) (k : Slot) :
    HasDerivAt (fun s => b.W (b.F (ray k z s)))
      (contract (gradient b.W (b.F z)) (b.dF k z)) 0 := by
  have hF : HasDerivAt (fun s => b.F (ray k z s)) (b.dF k z) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun a => along (h.deform i a) k
  have hW : HasFDerivAt b.W (fderiv ℝ b.W (b.F z)) (b.F (ray k z 0)) := by
    rw [ray_zero]
    exact h.potential.hasFDerivAt
  rw [← gradient_apply]
  exact hW.comp_hasDerivAt 0 hF

theorem kinetic_rate (h : b.Regular z) (k : Slot) :
    HasDerivAt (fun s => b.kinetic (ray k z s)) (dot (b.v z) (b.dv k z)) 0 := by
  apply ((HasDerivAt.sum (u := univ) fun i _ => (along (h.velocity i) k).pow 2).div_const
    (2 : ℝ)).congr_deriv
  simp only [sum_div, ray_zero, dot, dv]
  exact sum_congr rfl fun i _ => by norm_num; ring

theorem total_diff (h : b.Regular z) (k : Slot) :
    DifferentiableAt ℝ (b.total k) z := by
  have hW : DifferentiableAt ℝ (fun x => b.W (b.F x)) z :=
    h.potential.comp z (deformation_diff h)
  have ht : DifferentiableAt ℝ b.kinetic z := by
    unfold kinetic
    simp only [div_eq_mul_inv]
    exact (DifferentiableAt.sum (u := univ) fun i _ => (h.velocity i).pow 2).mul_const _
  exact ((h.u k).add ((h.m k).mul (hW.sub ht))).add
    (DifferentiableAt.sum fun i _ => (h.p i k).mul (h.velocity i))

theorem column_diff (h : b.Regular z) (a : Axis) (k : Slot) :
    DifferentiableAt ℝ (b.column a k) z := by
  have hd : DifferentiableAt ℝ b.ρ z := by
    have hm : b.mass 0 = b.ρ := by funext x; simp [mass]
    rw [← hm]
    exact h.m 0
  cases k using Fin.cases with
  | zero => exact differentiableAt_const (0 : ℝ)
  | succ j => simpa [column] using hd.mul (h.deform j a)

theorem evolution_diff (h : b.Regular z) (i a : Axis) (k : Slot) :
    DifferentiableAt ℝ (b.evolution i a k) z :=
  ((h.m k).mul (h.deform i a)).sub ((column_diff h a k).mul (h.velocity i))

theorem evolution_rate (h : b.Regular z) (i a : Axis) (k : Slot) :
    dx k (b.evolution i a k) z =
      dx k (b.mass k) z * b.F z i a + b.mass k z * b.dF k z i a -
      (dx k (b.column a k) z * b.v z i + b.column a k z * b.dv k z i) := by
  have d := ((along (h.m k) k).mul (along (h.deform i a) k)).sub
    ((along (column_diff h a k) k).mul (along (h.velocity i) k))
  simpa only [ray_zero, dF, dv] using (along (evolution_diff h i a k) k).unique d

theorem column_power (b : Field) (z : X) (i a : Axis) :
    ∑ k, b.column a k z * b.dv k z i = b.ρ z * stretch (b.grad z) (b.F z) i a := by
  rw [Fin.sum_univ_succ]
  simp only [column, dv, Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ, stretch,
    grad, mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem piola_transport (h : b.Regular z) (i a : Axis) :
    divergence (b.evolution i a) z = divergence b.mass z * b.F z i a +
      b.advect z i a - (divergence (b.column a) z * b.v z i +
        b.ρ z * stretch (b.grad z) (b.F z) i a) := by
  simp only [divergence, evolution_rate h, sum_sub_distrib, sum_add_distrib,
    column_power, sum_mul, advect]

end Field
end Kasumi.General.Bulk
#print axioms Kasumi.General.Bulk.matrix_expansion
#print axioms Kasumi.General.Bulk.gradient_apply
#print axioms Kasumi.General.Bulk.Field.total_flux
#print axioms Kasumi.General.Bulk.Field.stress_power
#print axioms Kasumi.General.Bulk.Field.deformation_diff
#print axioms Kasumi.General.Bulk.Field.stored_rate
#print axioms Kasumi.General.Bulk.Field.kinetic_rate
#print axioms Kasumi.General.Bulk.Field.total_diff
#print axioms Kasumi.General.Bulk.Field.column_diff
#print axioms Kasumi.General.Bulk.Field.evolution_diff
#print axioms Kasumi.General.Bulk.Field.evolution_rate
#print axioms Kasumi.General.Bulk.Field.column_power
#print axioms Kasumi.General.Bulk.Field.piola_transport
