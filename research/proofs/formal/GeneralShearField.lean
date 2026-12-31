import GeneralBulk
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Constant-density simple shear with an arbitrary translation. Each
carrier has unit shear viscosity, a fixed quadratic elastic energy and
a pressure independent of thermal energy. Coordinate zero is time. -/
noncomputable section
namespace Kasumi.General.Shear
open Coupled Finset

def field (G a U : ℝ) : Bulk.Field where
  ρ := fun _ => 1
  v := fun x i => if i = 0 then U + a * x 2 else 0
  e := fun x => 1 + a^2 * x 0
  pressure := fun _ => 1
  q := fun _ => 0
  F := fun x => shearMap (a * x 0)
  W := fun A => G / 2 * contract A A
  τ := fun _ i j => a * (shearGrad i j + shearGrad j i)

variable (G a U : ℝ)

theorem velocity_c1 (i : Axis) :
    ContDiff ℝ 1 (fun z => (field G a U).v z i) := by
  by_cases hi : i = 0 <;> simp only [field, hi, if_true, if_false]
  · exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Slot)))
  · exact contDiff_const

theorem deform_c1 (i j : Axis) :
    ContDiff ℝ 1 (fun z => (field G a U).F z i j) := by
  simp only [field, shearMap]
  exact contDiff_const.add ((contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot))).mul
    contDiff_const)

theorem stress (z : X) (i j : Axis) :
    (field G a U).stress z i j =
      (if i = j then -1 else 0) + a * (shearGrad i j + shearGrad j i) +
      (∑ l, G * shearMap (a * z 0) i l * shearMap (a * z 0) j l) := by
  simp only [Bulk.Field.stress, field, Bulk.gradient_quadratic, one_mul, elastic]

theorem stress_c1 (i j : Axis) :
    ContDiff ℝ 1 (fun z => (field G a U).stress z i j) := by
  simp only [stress]
  exact contDiff_const.add (ContDiff.sum (s := univ) fun l _ =>
    ((contDiff_const (c := G)).mul (deform_c1 G a U i l)).mul (deform_c1 G a U j l))

theorem mass_c1 (k : Slot) : ContDiff ℝ 1 ((field G a U).mass k) := by
  cases k using Fin.cases with
  | zero => exact contDiff_const (𝕜 := ℝ) (E := X) (c := (1 : ℝ) * 1)
  | succ j => exact (contDiff_const (c := (1 : ℝ))).mul (velocity_c1 G a U j)

theorem momentum_c1 (i : Axis) (k : Slot) :
    ContDiff ℝ 1 ((field G a U).momentum i k) := by
  refine ((mass_c1 G a U k).mul (velocity_c1 G a U i)).sub ?_
  cases k using Fin.cases with
  | zero => exact contDiff_const
  | succ j => exact stress_c1 G a U i j

theorem thermal_c1 (k : Slot) : ContDiff ℝ 1 ((field G a U).thermal k) := by
  have he : ContDiff ℝ 1 (field G a U).e := by
    simp only [field]
    exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot)))
  refine ((mass_c1 G a U k).mul he).add ?_
  cases k using Fin.cases <;> exact contDiff_const

theorem total_c1 (k : Slot) : ContDiff ℝ 1 ((field G a U).total k) := by
  have hw : ContDiff ℝ 1 (fun z => (field G a U).W ((field G a U).F z)) := by
    unfold field
    simp only [contract]
    exact contDiff_const.mul (ContDiff.sum (s := univ) fun i _ =>
      ContDiff.sum (s := univ) fun j _ => (deform_c1 G a U i j).mul (deform_c1 G a U i j))
  have hk : ContDiff ℝ 1 (field G a U).kinetic :=
    (ContDiff.sum (s := univ) fun i _ => (velocity_c1 G a U i).pow 2).div_const 2
  exact ((thermal_c1 G a U k).add ((mass_c1 G a U k).mul (hw.sub hk))).add
    (ContDiff.sum fun i _ => (momentum_c1 G a U i k).mul (velocity_c1 G a U i))

theorem column_c1 (j : Axis) (k : Slot) :
    ContDiff ℝ 1 ((field G a U).column j k) := by
  cases k using Fin.cases with
  | zero => exact contDiff_const
  | succ i => exact (contDiff_const (c := (1 : ℝ))).mul (deform_c1 G a U i j)

theorem evolution_c1 (i j : Axis) (k : Slot) :
    ContDiff ℝ 1 ((field G a U).evolution i j k) :=
  ((mass_c1 G a U k).mul (deform_c1 G a U i j)).sub
    ((column_c1 G a U j k).mul (velocity_c1 G a U i))

theorem regular (z : X) : (field G a U).Regular z where
  potential := Bulk.quadratic_diff G _
  velocity i := (velocity_c1 G a U i).differentiable le_rfl z
  deform i j := (deform_c1 G a U i j).differentiable le_rfl z
  m k := (mass_c1 G a U k).differentiable le_rfl z
  p i k := (momentum_c1 G a U i k).differentiable le_rfl z
  u k := (thermal_c1 G a U k).differentiable le_rfl z

end Kasumi.General.Shear
#print axioms Kasumi.General.Shear.velocity_c1
#print axioms Kasumi.General.Shear.deform_c1
#print axioms Kasumi.General.Shear.stress
#print axioms Kasumi.General.Shear.stress_c1
#print axioms Kasumi.General.Shear.mass_c1
#print axioms Kasumi.General.Shear.momentum_c1
#print axioms Kasumi.General.Shear.thermal_c1
#print axioms Kasumi.General.Shear.total_c1
#print axioms Kasumi.General.Shear.column_c1
#print axioms Kasumi.General.Shear.evolution_c1
#print axioms Kasumi.General.Shear.regular
