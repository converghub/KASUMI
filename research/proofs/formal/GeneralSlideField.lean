import GeneralBulk
import CoupledShear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Two fluids on a moving material sheet. Opposite drifts decay
through mutual drag. The shared shear dissipates at unit rate on
both sides. A conductive flux jump balances friction at the sheet. -/
noncomputable section
namespace Kasumi.General.Slide
open Coupled Finset

def sign (i : Bool) : ℝ := if i then 1 else -1
def offset (c : Bool) : ℝ := sign c / 2
def distance (s : ℝ) (x : X) := x 1 - s * x 0
def drift (x : X) := Real.exp (-2 * x 0)
def shear (j l : Axis) : ℝ := if j = 1 ∧ l = 0 then 1 else 0

variable (s : ℝ) (c i : Bool)

def speed (x : X) := distance s x + offset c + sign i * drift x

def field : Bulk.Field where
  ρ _ := 1
  v x j := if j = 0 then s else if j = 1 then speed s c i x else 0
  e x := 2 + x 0 - (drift x)^2 / 2 - offset c * distance s x
  pressure _ := 1
  q _ j := if j = 0 then offset c else 0
  F _ := 0
  W _ := 0
  τ _ j l := shear j l + shear l j

def force (x : X) (j : Axis) := if j = 1 then -2 * sign i * drift x else 0
def supply (x : X) := -2 * sign i * drift x * (distance s x + offset c)
def point (x : X) : Bulk.Point := ⟨field s c i, x, force i x, supply s c i x⟩

theorem distance_c1 : ContDiff ℝ 1 (distance s) :=
  (contDiff_apply ℝ ℝ (1 : Slot)).sub (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot)))

theorem drift_c1 : ContDiff ℝ 1 drift :=
  (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot))).exp

theorem speed_c1 : ContDiff ℝ 1 (speed s c i) :=
  ((distance_c1 s).add contDiff_const).add (contDiff_const.mul drift_c1)

theorem energy_c1 : ContDiff ℝ 1 (field s c i).e :=
  ((contDiff_const.add (contDiff_apply ℝ ℝ (0 : Slot))).sub
    ((drift_c1.pow 2).div_const 2)).sub (contDiff_const.mul (distance_c1 s))

theorem velocity_c1 (j : Axis) :
    ContDiff ℝ 1 (fun x => (field s c i).v x j) := by
  fin_cases j <;> simp +decide [field]
  · exact contDiff_const
  · exact speed_c1 s c i
  · exact contDiff_const

theorem stress (x : X) (j l : Axis) :
    (field s c i).stress x j l = (if j = l then -1 else 0) + (shear j l + shear l j) := by
  simp [Bulk.Field.stress, field, elastic]

theorem mass_c1 (k : Slot) : ContDiff ℝ 1 ((field s c i).mass k) := by
  cases k using Fin.cases with
  | zero => exact contDiff_const (𝕜 := ℝ) (E := X) (c := (1 : ℝ) * 1)
  | succ j => exact (contDiff_const (c := (1 : ℝ))).mul (velocity_c1 s c i j)

theorem momentum_c1 (j : Axis) (k : Slot) :
    ContDiff ℝ 1 ((field s c i).momentum j k) := by
  refine ((mass_c1 s c i k).mul (velocity_c1 s c i j)).sub ?_
  cases k using Fin.cases with
  | zero => exact contDiff_const
  | succ l =>
    change ContDiff ℝ 1 (fun x => (field s c i).stress x j l)
    simp only [stress]
    exact contDiff_const

theorem thermal_c1 (k : Slot) : ContDiff ℝ 1 ((field s c i).thermal k) := by
  refine ((mass_c1 s c i k).mul (energy_c1 s c i)).add ?_
  cases k using Fin.cases <;> exact contDiff_const

theorem total_c1 (k : Slot) : ContDiff ℝ 1 ((field s c i).total k) := by
  have hw : ContDiff ℝ 1 (fun x => (field s c i).W ((field s c i).F x)) :=
    contDiff_const
  have hk : ContDiff ℝ 1 (field s c i).kinetic :=
    (ContDiff.sum (s := univ) fun j _ => (velocity_c1 s c i j).pow 2).div_const 2
  exact ((thermal_c1 s c i k).add ((mass_c1 s c i k).mul (hw.sub hk))).add
    (ContDiff.sum fun j _ => (momentum_c1 s c i j k).mul (velocity_c1 s c i j))

theorem column_zero (a : Axis) : (field s c i).column a = 0 := by
  funext k x
  cases k using Fin.cases <;> simp [Bulk.Field.column, field]

theorem evolution_zero (j a : Axis) : (field s c i).evolution j a = 0 := by
  funext k x
  rw [Bulk.Field.evolution, column_zero]
  simp [field]

theorem regular (x : X) : (field s c i).Regular x where
  potential := differentiableAt_const _
  velocity j := (velocity_c1 s c i j).differentiable le_rfl x
  deform _ _ := differentiableAt_const _
  m k := (mass_c1 s c i k).differentiable le_rfl x
  p j k := (momentum_c1 s c i j k).differentiable le_rfl x
  u k := (thermal_c1 s c i k).differentiable le_rfl x

end Kasumi.General.Slide
#print axioms Kasumi.General.Slide.distance_c1
#print axioms Kasumi.General.Slide.drift_c1
#print axioms Kasumi.General.Slide.speed_c1
#print axioms Kasumi.General.Slide.energy_c1
#print axioms Kasumi.General.Slide.velocity_c1
#print axioms Kasumi.General.Slide.stress
#print axioms Kasumi.General.Slide.mass_c1
#print axioms Kasumi.General.Slide.momentum_c1
#print axioms Kasumi.General.Slide.thermal_c1
#print axioms Kasumi.General.Slide.total_c1
#print axioms Kasumi.General.Slide.column_zero
#print axioms Kasumi.General.Slide.evolution_zero
#print axioms Kasumi.General.Slide.regular
