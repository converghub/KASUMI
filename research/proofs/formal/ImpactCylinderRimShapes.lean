import ImpactCylinderRimMoments

/-! Smooth polynomial variations on the two shearing layers. Below them
a smooth transition returns to width one. All widths stay positive. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Rim (Arc)

def polynomialLens (n : ℕ) (b : ℝ) (hb : 0 < b) : Lens where
  span := fun y => 1 + b * y^(2*n) * Real.smoothTransition (y+1)
  smooth := by
    have hh : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    exact contDiff_const.add ((contDiff_const.mul (contDiff_id.pow (2*n))).mul
      (hh.comp (contDiff_id.add contDiff_const)))
  positive := fun y => add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mul_nonneg hb.le (Even.pow_nonneg (even_two_mul _) y))
      (Real.smoothTransition.nonneg _))

variable (n : ℕ) {b : ℝ} (hb : 0 < b)

theorem taper (y : ℝ) (hy : y ≤ -1) : (polynomialLens n b hb).span y = 1 := by
  simp [polynomialLens,Real.smoothTransition.zero_of_nonpos (show y+1 ≤ 0 by linarith)]

theorem profile_law (y : ℝ) (hy : 0 ≤ y) :
    (polynomialLens n b hb).span y = 1 + b * y^(2*n) := by
  simp [polynomialLens,Real.smoothTransition.one_of_one_le (show 1 ≤ y+1 by linarith)]

theorem design_moment (j : ℕ) (u w : ℝ) (hu : 0 ≤ u) (hw : u ≤ w) :
    (∫ y in u..w, (polynomialLens n b hb).span y * y^j) =
      (w^(j+1)-u^(j+1))/(j+1 : ℝ) +
      b * ((w^(2*n+j+1) - u^(2*n+j+1))/(2*n+j+1 : ℝ)) := by
  have he : (∫ y in u..w, (polynomialLens n b hb).span y * y^j) =
      ∫ y in u..w, y^j + b*y^(2*n+j) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hw] at hy
    dsimp only
    rw [profile_law n hb y (hu.trans hy.1),pow_add]
    ring
  have hp : Continuous (fun y : ℝ => y^j) := continuous_id.pow _
  have hq : Continuous (fun y : ℝ => b*y^(2*n+j)) := continuous_const.mul (continuous_id.pow _)
  rw [he,intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,polynomial_integral,polynomial_integral]
  norm_num

theorem shape_moments (c : Arc) :
    let g := polynomialLens n b hb
    sectionMoment g c driftZone = 2 + b * (2^(2*n+1)/(2*n+1 : ℝ)) ∧
    sectionMoment g c (lossZone false) = 1/3 + b * (1/(2*n+3 : ℝ)) ∧
    sectionMoment g c (lossZone true) = 7/3 + b * ((2^(2*n+3)-1)/(2*n+3 : ℝ)) ∧
    g.span 1 = 1+b := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [zeroth_band]
    simpa using design_moment n hb 0 0 2 le_rfl (by norm_num)
  · rw [lower_band]
    have h := design_moment n hb 2 0 1 le_rfl zero_le_one
    norm_num at h
    rw [h]
    ring
  · rw [upper_band]
    have h := design_moment n hb 2 1 2 zero_le_one (by norm_num)
    norm_num at h
    rw [h]
    ring
  rw [profile_law n hb _ zero_le_one,one_pow,mul_one]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.taper
#print axioms Kasumi.Impact.Atlas.Cylinder.profile_law
#print axioms Kasumi.Impact.Atlas.Cylinder.design_moment
#print axioms Kasumi.Impact.Atlas.Cylinder.shape_moments
