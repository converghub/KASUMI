import ImpactDiffuseFrontShearBand
import ImpactDiffuseFrontShearSpatial

/-!
A fully finite estimate in a nondegenerate unit-time, unit-depth calorimeter. The integers
controlling spatial quadrature and the temperature table are independent. Every lateral node
reuses the same table.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Real Calorimetry

variable (a b : ℝ) (m : ℕ)

def lateralStep := (b-a)/(m+1 : ℝ)
def positionAt (i : ℕ) := a + i*lateralStep a b m

theorem position_zero : positionAt a b m 0 = a := by simp [positionAt]
theorem position_last : positionAt a b m (m+1) = b := by
  rw [positionAt,lateralStep,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity),
    add_sub_cancel]

theorem position_next (i : ℕ) :
    positionAt a b m (i+1) - positionAt a b m i = lateralStep a b m := by
  simp [positionAt]
  ring

def bandBudget (n : ℕ) (η : ℝ) := budget n η + (1/4+log 2)/(2*(m+1 : ℝ))

theorem bandBudget_pos (n : ℕ) (η : ℝ) (hη : 0 ≤ η) : 0 < bandBudget m n η :=
  add_pos (budget_pos n η hη) (div_pos (add_pos (by norm_num) (log_pos (by norm_num)))
    (by positivity))

variable {n : ℕ} (D : Regime) (q : Fin n → ℝ)

def bandEstimate := trapezoids m (positionAt a b m) (tableHeat D q ∘ positionAt a b m)

variable {D q} {G : Plane → ℝ} {η : ℝ} (P : Waves)
variable (hg : Common D.toMedium G) (hq : TableOK D G q η) (hη : 0 ≤ η) (ha : a < b)

include hg hq hη ha in
theorem band_error :
    |bandEstimate a b m D q - Calorimetry.shock (experiment D P) G (sensor D P a b).φ| <
      (b-a)*D.heating * bandBudget m n η := by
  have hd : 0 < lateralStep a b m := div_pos (sub_pos.mpr ha) (by positivity)
  have h := spatial_control (frontHeat D G) (variationControl D G) (tableHeat D q)
    (D.heating*budget n η) (regular_heat hg) (controlled_heat hg)
    (fun z => table_bound z hg hq hη) _ m _ hd.le (position_next a b m)
  rw [position_zero,position_last] at h
  rw [band_integral D P G a b ha.le]
  apply h.trans_lt
  apply lt_of_lt_of_eq (add_lt_add_left (mul_lt_mul_of_pos_left
    (variation_budget hg a b ha) (half_pos hd)) _)
  rw [lateralStep,bandBudget]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

include hg hq hη ha in
theorem band_work_error :
    |(D.input*(b-a) - bandEstimate a b m D q) -
      Flow.work (mesh D P) (loads (experiment D P) G) (sensor D P a b).φ| <
        (b-a)*D.heating * bandBudget m n η := by
  rw [←band_total P a b hg ha.le,sub_right_comm,add_sub_cancel_left,abs_sub_comm]
  exact band_error a b m P hg hq hη ha

include hg hq hη ha in
theorem band_relative :
    |bandEstimate a b m D q - Calorimetry.shock (experiment D P) G (sensor D P a b).φ| <
      Calorimetry.shock (experiment D P) G (sensor D P a b).φ * (4 * bandBudget m n η) := by
  apply (band_error a b m P hg hq hη ha).trans_le
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [band_lower P a b hg ha.le])
    (bandBudget_pos m n η hη).le

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.position_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.position_last
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.position_next
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.bandBudget_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_error
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_work_error
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_relative
