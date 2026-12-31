import GeneralBulk
import CoupledShear
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A planar gas wave admits an arbitrary positive smooth transverse
profile. Density, caloric energy and speed vary together, leaving the
pressure constant on each side. Coordinates are time, x, y and z. -/
noncomputable section
namespace Kasumi.General.Shock
open Coupled Finset

structure Profile where
  a : Scalar
  pos : ∀ x, 0 < a x
  smooth : ContDiff ℝ 1 a
  transverse : ∀ x y, x 2 = y 2 → x 3 = y 3 → a x = a y

variable (f : Profile) (s r v h : ℝ)

def field : Bulk.Field where
  ρ x := r / (f.a x)^2
  v x i := if i = 0 then s + v * f.a x else 0
  e x := h * (f.a x)^2
  pressure _ := r * h
  q _ := 0
  F _ := 0
  W _ := 0
  τ _ := 0

def point (x : X) : Bulk.Point := ⟨field f s r v h, x, 0, 0⟩

theorem density_c1 : ContDiff ℝ 1 (field f s r v h).ρ :=
  contDiff_const.div (f.smooth.pow 2) (fun x => pow_ne_zero _ (f.pos x).ne')

theorem velocity_c1 (i : Axis) :
    ContDiff ℝ 1 (fun x => (field f s r v h).v x i) := by
  by_cases hi : i = 0 <;> simp only [field, hi, if_true, if_false]
  · exact contDiff_const.add (contDiff_const.mul f.smooth)
  · exact contDiff_const

theorem stress (x : X) (i j : Axis) :
    (field f s r v h).stress x i j = if i = j then -(r * h) else 0 := by
  simp [Bulk.Field.stress, field, elastic]

theorem mass_c1 (k : Slot) : ContDiff ℝ 1 ((field f s r v h).mass k) := by
  cases k using Fin.cases with
  | zero => exact (density_c1 f s r v h).mul (contDiff_const (c := (1 : ℝ)))
  | succ j => exact (density_c1 f s r v h).mul (velocity_c1 f s r v h j)

theorem momentum_c1 (i : Axis) (k : Slot) :
    ContDiff ℝ 1 ((field f s r v h).momentum i k) := by
  refine ((mass_c1 f s r v h k).mul (velocity_c1 f s r v h i)).sub ?_
  cases k using Fin.cases with
  | zero => exact contDiff_const
  | succ j =>
    change ContDiff ℝ 1 (fun x => (field f s r v h).stress x i j)
    simp only [stress]
    exact contDiff_const

theorem thermal_c1 (k : Slot) : ContDiff ℝ 1 ((field f s r v h).thermal k) := by
  have he : ContDiff ℝ 1 (field f s r v h).e :=
    (contDiff_const (c := h)).mul (f.smooth.pow 2)
  refine ((mass_c1 f s r v h k).mul he).add ?_
  cases k using Fin.cases <;> exact contDiff_const

theorem total_c1 (k : Slot) : ContDiff ℝ 1 ((field f s r v h).total k) := by
  have hw : ContDiff ℝ 1 (fun x => (field f s r v h).W ((field f s r v h).F x)) :=
    contDiff_const
  have hk : ContDiff ℝ 1 (field f s r v h).kinetic :=
    (ContDiff.sum (s := univ) fun i _ => (velocity_c1 f s r v h i).pow 2).div_const 2
  exact ((thermal_c1 f s r v h k).add ((mass_c1 f s r v h k).mul (hw.sub hk))).add
    (ContDiff.sum fun i _ => (momentum_c1 f s r v h i k).mul (velocity_c1 f s r v h i))

theorem column_zero (a : Axis) : (field f s r v h).column a = 0 := by
  funext k x
  cases k using Fin.cases <;> simp [Bulk.Field.column, field]

theorem evolution_zero (i a : Axis) : (field f s r v h).evolution i a = 0 := by
  funext k x
  rw [Bulk.Field.evolution, column_zero]
  simp [field]

theorem regular (x : X) : (field f s r v h).Regular x where
  potential := differentiableAt_const _
  velocity i := (velocity_c1 f s r v h i).differentiable le_rfl x
  deform _ _ := differentiableAt_const _
  m k := (mass_c1 f s r v h k).differentiable le_rfl x
  p i k := (momentum_c1 f s r v h i k).differentiable le_rfl x
  u k := (thermal_c1 f s r v h k).differentiable le_rfl x

end Kasumi.General.Shock
#print axioms Kasumi.General.Shock.density_c1
#print axioms Kasumi.General.Shock.velocity_c1
#print axioms Kasumi.General.Shock.stress
#print axioms Kasumi.General.Shock.mass_c1
#print axioms Kasumi.General.Shock.momentum_c1
#print axioms Kasumi.General.Shock.thermal_c1
#print axioms Kasumi.General.Shock.total_c1
#print axioms Kasumi.General.Shock.column_zero
#print axioms Kasumi.General.Shock.evolution_zero
#print axioms Kasumi.General.Shock.regular
