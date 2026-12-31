import ImpactCylinderRimDensity

/-! Three vertical moments. The cut below the sliding pair does not
enter them. The material seam belongs to the fluid side for the volume
selection and is an independent surface contribution. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Rim (Arc)

variable (g : Lens) (c : Arc)

theorem zeroth_band : sectionMoment g c driftZone = ∫ y in (0:ℝ)..2, g.span y := by
  have he : (Ioo (-2-c.R) 2).indicator (fun y => g.span y * driftZone y) =
      (Ioo 0 2).indicator g.span := by
    funext y
    by_cases hy : y ≤ 0
    · simp [indicator_apply,driftZone,hy,not_lt.mpr hy]
    have hz : -2-c.R < y := by linarith [c.radius]
    simp [indicator_apply,driftZone,hz,hy,not_le.mp hy]
  rw [sectionMoment,he,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]

theorem lower_band : sectionMoment g c (lossZone false) = ∫ y in (0:ℝ)..1, g.span y*y^2 := by
  have he : (Ioo (-2-c.R) 2).indicator (fun y => g.span y * lossZone false y) =
      (Ioc 0 1).indicator (fun y => g.span y*y^2) := by
    funext y
    by_cases hy : y ≤ 0
    · simp [indicator_apply,lossZone,hy,not_lt.mpr hy]
    have hz : -2-c.R < y := by linarith [c.radius]
    by_cases hu : y ≤ 1
    · simp [indicator_apply,lossZone,hz,hy,hu,not_le.mp hy,show y < 2 by linarith]
    simp [indicator_apply,lossZone,hz,hy,hu]
  rw [sectionMoment,he,integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le zero_le_one]

theorem upper_band : sectionMoment g c (lossZone true) = ∫ y in (1:ℝ)..2, g.span y*y^2 := by
  have he : (Ioo (-2-c.R) 2).indicator (fun y => g.span y * lossZone true y) =
      (Ioo 1 2).indicator (fun y => g.span y*y^2) := by
    funext y
    by_cases hy : y ≤ 1
    · simp [indicator_apply,lossZone,hy,not_lt.mpr hy]
    have hz : -2-c.R < y := by linarith [c.radius]
    simp [indicator_apply,lossZone,hz,hy,not_le.mp hy,show ¬ y ≤ 0 by linarith]
  rw [sectionMoment,he,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]

theorem polynomial_integral (u w : ℝ) (m : ℕ) :
    (∫ y in u..w, y^m) = (w^(m+1)-u^(m+1))/(m+1 : ℝ) := by
  have he (y : ℝ) : HasDerivAt (fun z : ℝ => z^(m+1)/(m+1 : ℝ)) (y^m) y := by
    apply (((hasDerivAt_id' y).pow (m+1)).div_const (m+1 : ℝ)).congr_deriv
    simp
    field_simp
  rw [sub_div]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => he y)
    ((continuous_id.pow m).intervalIntegrable _ _)

theorem rectangle_moments :
    sectionMoment rectangular c driftZone = 2 ∧ sectionMoment rectangular c (lossZone false) = 1/3 ∧
      sectionMoment rectangular c (lossZone true) = 7/3 := by
  rw [zeroth_band,lower_band,upper_band]
  norm_num [rectangular,polynomial_integral]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.zeroth_band
#print axioms Kasumi.Impact.Atlas.Cylinder.lower_band
#print axioms Kasumi.Impact.Atlas.Cylinder.upper_band
#print axioms Kasumi.Impact.Atlas.Cylinder.polynomial_integral
#print axioms Kasumi.Impact.Atlas.Cylinder.rectangle_moments
