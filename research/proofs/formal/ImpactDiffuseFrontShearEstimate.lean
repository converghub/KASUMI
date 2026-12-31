import ImpactDiffuseFrontShearSampling

/-!
A computable point estimate of shock heating and reversible work for any allowed material. The
radius includes deterministic temperature errors of either sign, with no independence
assumption. All other heating channels vanish in this model.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Finset

variable (D : Regime) (y : ℝ) (n : ℕ) (q : ℕ → ℝ) (η : ℝ)

def estimate := D.heating * (fraction y + spacing D y n * ((∑ i ∈ range n, q i)+1/2))
def radius := D.heating * (spacing D y n * (1/2 + n*η))
def budget := Real.log 4 * (1 / (2*(n+1 : ℝ)) + η)

theorem same_estimate {r : ℕ → ℝ} (h : ∀ i < n, q i = r i) :
    estimate D y n q = estimate D y n r := by
  rw [estimate,estimate,sum_congr rfl (fun i hi => h i (mem_range.mp hi))]

theorem budget_pos (hη : 0 ≤ η) : 0 < budget n η :=
  mul_pos (Real.log_pos (by norm_num)) (add_pos_of_pos_of_nonneg (by positivity) hη)

theorem radius_bound (hη : 0 ≤ η) : radius D y n η < D.heating * budget n η := by
  apply mul_lt_mul_of_pos_left _ D.heat_pos
  rw [spacing,budget,div_mul_eq_mul_div]
  have hn : 0 < (n : ℝ)+1 := by positivity
  have h : (1/2+n*η)/(n+1 : ℝ) ≤ 1/(2*(n+1 : ℝ)) + η := by
    rw [div_le_iff₀ hn,add_mul,show 1/(2*((n:ℝ)+1))*((n:ℝ)+1) = 1/2 by field_simp; ring]
    linarith only [hη]
  rw [mul_div_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (width_pos D y).le)
    (mul_lt_mul_of_pos_right (width_bounds D y).2 (by positivity))

variable {D y n q η} {G : Plane → ℝ} (hg : Common D.toMedium G) (hq : Samples D G y n q η)

include hg hq in
theorem heat_error : |estimate D y n q - frontHeat D G y| < radius D y n η := by
  let E i := reducedEnergy D G (knot D y n i)
  let T i := temperature D G (knot D y n i)
  have hi (i : ℕ) (_ : i ≤ n) :
      spacing D y n*T i < E (i+1)-E i ∧ E (i+1)-E i < spacing D y n*T (i+1) := by
    have h := energy_step hg (distinct_knots D y n (Nat.lt_succ_self i))
    rw [next_knot] at h
    exact h
  have ht : T (n+1) = 1 := by simp only [T,final_knot,temp_anchor hg]
  have h := interior_estimate n _ E T (spacing_pos D y n) (temp_positive hg _) ht hi q η hq
  simp only [E,first_knot,final_knot] at h
  rw [estimate,caloric_path hg y,←mul_sub,add_sub_add_left_eq_sub,abs_mul,
    abs_of_pos D.heat_pos]
  exact mul_lt_mul_of_pos_left h D.heat_pos

include hg hq in
theorem work_error :
    |(D.input - estimate D y n q) - frontWork D G y| < radius D y n η := by
  rw [←fixed_total D (G:=G) y,sub_right_comm,add_sub_cancel_left,abs_sub_comm]
  exact heat_error hg hq

include hg hq in
theorem relative_error (hη : 0 ≤ η) :
    |estimate D y n q - frontHeat D G y| < frontHeat D G y * (4 * budget n η) := by
  apply (heat_error hg hq).trans
  apply (radius_bound D y n η hη).trans
  rw [←mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith only [lower_heat hg y]) (budget_pos n η hη)

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.same_estimate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.budget_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.radius_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.heat_error
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.work_error
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.relative_error
