import ImpactLensExactPrimitive

/-! The exact centroid and second moment of an entire transition, including its saturated right tail. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


variable {h c l r : ℝ}

theorem cut (hh : 0 < h) (hl : l ≤ start h c) (hr : finish h c ≤ r)
    {w : ℝ → ℝ} (hw : Continuous w) {P : ℝ → ℝ}
    (hd : ∀ y ∈ uIcc (start h c) (finish h c), HasDerivAt P (step h c y*w y) y) :
    (∫ y in l..r, step h c y*w y) =
      P (finish h c) - P (start h c) + ∫ y in finish h c..r, w y := by
  have ha := ((smooth h c).continuous.mul hw).intervalIntegrable (μ:=volume)
  have he : EqOn (fun y => step h c y*w y) 0 (uIcc l (start h c)) := by
    rw [uIcc_of_le hl]
    intro y hy
    simp [before hh hy.2]
  have hf : EqOn (fun y => step h c y*w y) w (uIcc (finish h c) r) := by
    rw [uIcc_of_le hr]
    intro y hy
    simp [after hh hy.1]
  rw [←intervalIntegral.integral_add_adjacent_intervals (ha l (finish h c)) (ha _ r),
    ←intervalIntegral.integral_add_adjacent_intervals (ha l (start h c)) (ha _ (finish h c)),
    intervalIntegral.integral_congr he,intervalIntegral.integral_congr hf,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ha _ _)]
  simp

theorem mean_eq (hh : 0 < h) (hl : l ≤ start h c) (hr : finish h c ≤ r) :
    (∫ y in l..r, step h c y) = r-c := by
  have hu := cut hh hl hr (w := fun _ => 1) continuous_const (P := area h c)
    (fun y hy => by rw [mul_one]; exact area_derivative hh hy)
  obtain ⟨h₁,h₂⟩ := endpoints hh c
  norm_num [area,h₁,h₂,primitive] at hu
  rw [hu,finish]
  ring

theorem weighted_eq (hh : 0 < h) (hl : l ≤ start h c) (hr : finish h c ≤ r) :
    (∫ y in l..r, step h c y*y^2) = (r^3-cube h c)/3 := by
  rw [cut hh hl hr (w := fun y => y^2) (continuous_id.pow 2)
    (fun _ => moment_derivative hh),polynomial_integral]
  obtain ⟨h₁,h₂⟩ := endpoints hh c
  norm_num [moment,h₁,h₂,primitive]
  unfold finish start cube
  ring

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.cut
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.mean_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.weighted_eq
