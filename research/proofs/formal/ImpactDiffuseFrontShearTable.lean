import ImpactDiffuseFrontShearClipped
import ImpactDiffuseFrontShearTrapezoid

/-!
One table with n entries at a fixed Mach number controls every transverse location
simultaneously. Its length is independent of the incident strength, wave pair and target
point. The entries depend on the material and incident strength.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

variable {n : ℕ} (D : Regime) (G : Plane → ℝ) (q : Fin n → ℝ) (η y : ℝ)

def TableOK := ∀ i, |q i - readings D G n i| ≤ η

def tableHeat := D.heating * (fraction y + trapezoids n (clipped D y n) (pad q))

theorem table_exact : TableOK D G (readings D G n) 0 := by
  intro i
  simp

theorem table_units (h : ∀ i, |q i-tval G (siteAt D n i)| ≤ D.gain*η) :
    TableOK D G (fun i => q i / D.gain) η := by
  intro i
  rw [readings,div_sub_div_same,abs_div,abs_of_pos D.gain_pos,
    div_le_iff₀ D.gain_pos,mul_comm η]
  exact h i

theorem shared_budget (hη : 0 ≤ η) :
    meshWidth n/2 + width D y*η ≤ budget n η := by
  rw [meshWidth,budget,mul_add]
  exact add_le_add (le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)) (mul_le_mul_of_nonneg_right (width_bounds D y).2.le hη)

variable {D G q η} (hg : Common D.toMedium G) (hq : TableOK D G q η) (hη : 0 ≤ η)

include hg hq hη in
theorem table_bound :
    |tableHeat D q y - frontHeat D G y| ≤ D.heating * budget n η := by
  have he := sum_bound n (clipped D y n) (fun i => reducedEnergy D G (clipped D y n i))
    (readingAt D G n) (pad q) (meshWidth n) η rfl (pad_upper n _)
    (fun i _ => portion_bounds D y n i) (fun i => reading_increases n i hg)
    (fun i => portion_enclosure y n i hg) (fun i => pad_error n i q _ η hη hq)
  simp only [clipped_first,clipped_final] at he
  rw [tableHeat,caloric_path hg,←mul_sub,add_sub_add_left_eq_sub,abs_mul,
    abs_of_pos D.heat_pos]
  exact mul_le_mul_of_nonneg_left (he.trans (shared_budget D η y hη)) D.heat_pos.le

include hg hq hη in
theorem table_work :
    |D.input-tableHeat D q y-frontWork D G y| ≤ D.heating * budget n η := by
  rw [←fixed_total D (G:=G) y,sub_right_comm,add_sub_cancel_left,abs_sub_comm]
  exact table_bound y hg hq hη

include hg hq hη in
theorem table_relative :
    |tableHeat D q y - frontHeat D G y| < frontHeat D G y * (4 * budget n η) := by
  apply (table_bound y hg hq hη).trans_lt
  rw [←mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith only [lower_heat hg y]) (budget_pos n η hη)

include hg hq hη in
theorem table_sufficient (tol : ℝ) (ht : 4*Real.log 4*η < tol) (hn : count η tol ≤ n) :
    |tableHeat D q y - frontHeat D G y| < tol * frontHeat D G y := by
  apply (table_relative y hg hq hη).trans
  rw [mul_comm tol]
  exact mul_lt_mul_of_pos_left (enough η tol ht n hn) (physical D G hg y).2.1

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.table_exact
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.table_units
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shared_budget
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.table_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.table_work
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.table_relative
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.table_sufficient
