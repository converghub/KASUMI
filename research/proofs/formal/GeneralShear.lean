import GeneralShearField
import CoupledShear

/-! Simple shear satisfies the conservative laws for every stiffness,
signed shear rate and translation velocity. The thermal and elastic
parts of the energy are tracked separately. -/
noncomputable section
namespace Kasumi.General.Shear
open Coupled Finset

def point (G a U : ℝ) (z : X) : Bulk.Point := ⟨field G a U, z, 0, 0⟩

variable (G a U : ℝ) (z : X)

theorem grad :
    (field G a U).grad z = fun i j => a * shearGrad i j := by
  funext i j
  by_cases hi : i = 0
  · have d := (((hasFDerivAt_apply (𝕜 := ℝ) (2 : Slot) z).const_mul a).const_add U).fderiv
    simp only [Bulk.Field.grad, field, hi, if_true, dx, d,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply]
    fin_cases j <;> simp +decide [basis, Pi.single_apply, shearGrad]
  · simp [Bulk.Field.grad, field, hi, dx, shearGrad]

theorem viscous : (point G a U z).viscous = a^2 := by
  simp only [Bulk.Point.viscous, point, Bulk.Field.viscous, grad]
  simp +decide [field, contract, shearGrad, Fin.sum_univ_three, sq]

theorem compression : (point G a U z).compression = 0 := by
  simp only [Bulk.Point.compression, point, Bulk.Field.compression, grad, trace]
  simp +decide [shearGrad, Fin.sum_univ_three]

theorem curl : (field G a U).grad z 1 0 - (field G a U).grad z 0 1 = -a := by
  norm_num [grad, shearGrad]

theorem orientation : jac ((field G a U).F z) = 1 := shear_volume _

theorem positive (ht : 0 ≤ z 0) : 0 < (field G a U).e z :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg a) ht)

theorem continuity : divergence (field G a U).mass z = 0 := by
  refine sum_eq_zero fun k _ => Coupled.Shear.unchanged ((regular G a U z).m k) ?_
  intro s
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [Bulk.Field.mass, Fin.cases_succ]
    fin_cases j <;> simp +decide [field, ray, basis, Pi.single_apply]

theorem impulse (i : Axis) : divergence ((field G a U).momentum i) z = 0 := by
  refine sum_eq_zero fun k _ => Coupled.Shear.unchanged ((regular G a U z).p i k) ?_
  intro s
  cases k using Fin.cases with
  | zero => simp +decide [Bulk.Field.momentum, Bulk.Field.mass, Bulk.Field.traction,
      field, ray, basis, Pi.single_apply]
  | succ j =>
    simp only [Bulk.Field.momentum, Bulk.Field.mass, Bulk.Field.traction,
      Fin.cases_succ, stress]
    fin_cases j <;> simp +decide [field, ray, basis, Pi.single_apply]

theorem piola (j : Axis) : divergence ((field G a U).column j) z = 0 := by
  refine sum_eq_zero fun k _ =>
    Coupled.Shear.unchanged ((column_c1 G a U j k).differentiable le_rfl z) ?_
  intro s
  cases k using Fin.cases with
  | zero => rfl
  | succ i => simp [Bulk.Field.column, field, ray, basis, Pi.single_apply]

theorem rate : (point G a U z).thermalRate = a^2 := by
  change divergence (field G a U).thermal z = _
  unfold divergence
  rw [Fin.sum_univ_succ]
  have hs (j : Axis) : dx j.succ ((field G a U).thermal j.succ) z = 0 := by
    refine Coupled.Shear.unchanged ((regular G a U z).u _) ?_
    intro s
    simp only [Bulk.Field.thermal, Bulk.Field.mass, Fin.cases_succ]
    fin_cases j <;> simp +decide [field, ray, basis, Pi.single_apply]
  simp only [hs, sum_const_zero, add_zero]
  apply (along ((regular G a U z).u 0) 0).unique
  simpa [Bulk.Field.thermal, Bulk.Field.mass, field, ray, basis] using
    ((((hasDerivAt_id' (0 : ℝ)).const_add (z 0)).const_mul (a^2)).const_add 1)

theorem kinematics (i j : Axis) : (field G a U).advect z i j =
    (field G a U).ρ z * stretch ((field G a U).grad z) ((field G a U).F z) i j := by
  have hs (k : Axis) : (field G a U).dF k.succ z i j = 0 := by
    refine Coupled.Shear.unchanged ((regular G a U z).deform i j) ?_
    intro s
    simp [field, ray, basis, Pi.single_apply]
  have ht : (field G a U).dF 0 z i j =
      stretch shearGrad (shearMap (a * z 0)) i j * a := by
    apply (along ((regular G a U z).deform i j) 0).unique
    simpa [field, ray, basis, Function.comp_def] using
      (shear_path (a * (z 0 + (0 : ℝ))) i j).comp (0 : ℝ)
        (((hasDerivAt_id' 0).const_add (z 0)).const_mul a)
  unfold Bulk.Field.advect
  rw [Fin.sum_univ_succ, grad, ht]
  simp only [hs, mul_zero, sum_const_zero, add_zero]
  simp [Bulk.Field.mass, field, stretch, sum_mul]
  exact sum_congr rfl fun k _ => by ring

theorem laws : (point G a U z).Laws := by
  refine Bulk.Point.laws_of_heat (regular G a U z) one_pos (continuity G a U z)
    (impulse G a U z) (piola G a U z) (kinematics G a U z) ?_
  rw [rate, compression, viscous]
  simp [point, Bulk.dot]

end Kasumi.General.Shear
#print axioms Kasumi.General.Shear.grad
#print axioms Kasumi.General.Shear.viscous
#print axioms Kasumi.General.Shear.compression
#print axioms Kasumi.General.Shear.curl
#print axioms Kasumi.General.Shear.orientation
#print axioms Kasumi.General.Shear.positive
#print axioms Kasumi.General.Shear.continuity
#print axioms Kasumi.General.Shear.impulse
#print axioms Kasumi.General.Shear.piola
#print axioms Kasumi.General.Shear.rate
#print axioms Kasumi.General.Shear.kinematics
#print axioms Kasumi.General.Shear.laws
