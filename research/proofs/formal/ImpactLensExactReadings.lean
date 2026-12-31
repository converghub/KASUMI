import ImpactLensExactCut

/-! Normalized geometric signatures of the masks. The shock contributes the same unit coefficient to every reading and needs no additional moment. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


structure Signature (f : ℝ → ℝ) (u v w z : ℝ) : Prop where
  regular : ContDiff ℝ 1 f
  mass : (∫ y in (0:ℝ)..2, f y)/2 = u
  fluid : 3*(∫ y in (0:ℝ)..1, f y*y^2) = v
  solid : 3/7*(∫ y in (1:ℝ)..2, f y*y^2) = w
  seam : f 1 = z

theorem uniform (k : ℝ) : Signature (fun _ => k) k k k k := by
  refine ⟨contDiff_const,?_,?_,?_,rfl⟩
  · norm_num
  · rw [intervalIntegral.integral_const_mul,polynomial_integral]
    norm_num
    ring
  rw [intervalIntegral.integral_const_mul,polynomial_integral]
  norm_num
  ring

variable {f g : ℝ → ℝ} {u v w z u' v' w' z' : ℝ}

theorem sum (hf : Signature f u v w z) (hg : Signature g u' v' w' z') :
    Signature (fun y => f y+g y) (u+u') (v+v') (w+w') (z+z') := by
  have h (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a) :=
    (ha.continuous.mul (show Continuous (fun y : ℝ => y^2) from continuous_id.pow 2)).intervalIntegrable
      (μ:=volume)
  refine ⟨hf.regular.add hg.regular,?_,?_,?_,by rw [hf.seam,hg.seam]⟩
  · rw [intervalIntegral.integral_add (hf.regular.continuous.intervalIntegrable _ _)
      (hg.regular.continuous.intervalIntegrable _ _),add_div,hf.mass,hg.mass]
  · simp only [add_mul]
    rw [intervalIntegral.integral_add (h f hf.regular _ _) (h g hg.regular _ _),
      mul_add,hf.fluid,hg.fluid]
  simp only [add_mul]
  rw [intervalIntegral.integral_add (h f hf.regular _ _) (h g hg.regular _ _),
    mul_add,hf.solid,hg.solid]

theorem scale (k : ℝ) (hf : Signature f u v w z) :
    Signature (fun y => k*f y) (k*u) (k*v) (k*w) (k*z) := by
  refine ⟨contDiff_const.mul hf.regular,?_,?_,?_,by rw [hf.seam]⟩
  · rw [intervalIntegral.integral_const_mul,mul_div_assoc,hf.mass]
  · simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul,mul_left_comm 3,hf.fluid]
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul,mul_left_comm (3/7:ℝ),hf.solid]

theorem diff (hf : Signature f u v w z) (hg : Signature g u' v' w' z') :
    Signature (fun y => f y-g y) (u-u') (v-v') (w-w') (z-z') := by
  simpa only [neg_one_mul,sub_eq_add_neg] using sum hf (scale (-1) hg)

variable {h c : ℝ}

theorem lower (hh : 0 < h) (ha : 0 ≤ start h c) (hb : finish h c ≤ 1) :
    Signature (step h c) ((2-c)/2) (1-cube h c) 1 1 := by
  have hw : EqOn (fun y => step h c y*y^2) (fun y => y^2) (uIcc 1 2) := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    intro y hy
    simp only [after hh (hb.trans hy.1),one_mul]
  refine ⟨smooth _ _,?_,?_,?_,after hh hb⟩
  · rw [mean_eq hh ha (hb.trans (by norm_num : (1:ℝ) ≤ 2))]
  · rw [weighted_eq hh ha hb]
    ring
  rw [intervalIntegral.integral_congr hw,polynomial_integral]
  norm_num

theorem upper (hh : 0 < h) (ha : 1 ≤ start h c) (hb : finish h c ≤ 2) :
    Signature (step h c) ((2-c)/2) 0 ((8-cube h c)/7) 0 := by
  have hw : EqOn (fun y => step h c y*y^2) 0 (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro y hy
    simp [before hh (hy.2.trans ha)]
  refine ⟨smooth _ _,?_,?_,?_,before hh ha⟩
  · rw [mean_eq hh (zero_le_one.trans ha) hb]
  · rw [intervalIntegral.integral_congr hw]
    simp
  rw [weighted_eq hh ha hb]
  ring

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.uniform
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.sum
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.scale
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.diff
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.lower
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.upper
