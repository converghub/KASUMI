import ImpactDiffuseFrontShearPairs

/-!
Exact absolute-error risk for two fixed materials after the same campaign. The optimal
midpoint and radius here apply to this pair. The radius is a lower bound for the full
admissible class. These statements hold simultaneously at every point or positive-width window
of every targeted regime.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

theorem worst_pair (z c h : ℝ) (hh : 0 ≤ h) :
    max |z-(c-h)| |z-(c+h)| = |z-c| + h := by
  rcases le_total z c with hz | hz
  · rw [abs_of_nonpos (sub_nonpos.mpr hz),abs_of_nonpos (show z-(c+h) ≤ 0 by linarith)]
    rw [max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr hz),abs_of_nonneg (show 0 ≤ z-(c-h) by linarith)]
  rw [max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
  ring

variable {w : Medium} {T : Campaign w} {K : Set ℝ} {G H : Plane → ℝ} {u : ℝ}
variable (hg : CompatibleShift T K G u) (hh : CompatibleShift T K H (-u)) (hu : 0 < u)
variable (D : Regime) (hw : D.toMedium = w) (hm : D.mach ∈ K)

include hg hh hu hw hm in
theorem point_risk (y z : ℝ) :
    max |z-frontHeat D G y| |z-frontHeat D H y| = |z-D.heating| + D.m*u := by
  rw [((joint_effect hg D hw hm).2.1 y).2,((joint_effect hh D hw hm).2.1 y).2,
    mul_neg,sub_neg_eq_add]
  exact worst_pair _ _ _ (mul_pos D.m_pos hu).le

include hg hh hu hw hm in
theorem band_risk (P : Waves) (a b z : ℝ) (ha : a < b) :
    max |z-Calorimetry.shock (experiment D P) G (sensor D P a b).φ|
        |z-Calorimetry.shock (experiment D P) H (sensor D P a b).φ| =
      |z-D.heating*(b-a)| + D.m*u*(b-a) := by
  have h₁ := (((joint_effect hg D hw hm).2.2 P).2.1 a b ha).2.2
  have h₂ := (((joint_effect hh D hw hm).2.2 P).2.1 a b ha).2.2
  rw [h₁,h₂,mul_neg,neg_mul,neg_neg,←sub_eq_add_neg]
  exact worst_pair _ _ _ (mul_pos (mul_pos D.m_pos hu) (sub_pos.mpr ha)).le

theorem risk_floor (u : ℝ) (hu : 0 < u) (h : D.toMedium = w) :
    3*w.c*u < D.m*u := by
  rw [D.mass,←h]
  exact mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right
    (mul_pos (by norm_num) D.c_pos) D.compressive) hu

include hg hh hu hw hm in
theorem sharp_proxy (P : Waves) (x : X) (hx : OnPlane D x)
    (ho : incident D P (x 0) ≠ 0) (z : ℝ) :
    max |z-frontHeat D G (x 2)| |z-frontHeat D H (x 2)| = D.m*u ↔
      z = pvEstimate D P x := by
  rw [point_risk hg hh hu D hw hm,add_eq_right,abs_eq_zero,sub_eq_zero,
    baseline_estimate D _ _ hx ho]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.worst_pair
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.point_risk
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_risk
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.risk_floor
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.sharp_proxy
