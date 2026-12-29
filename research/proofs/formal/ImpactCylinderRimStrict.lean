import ImpactCylinderRimFinite

/-! A continuous width cannot saturate the optimal drag test. Saturation
would force two different one-sided values at the same median. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


variable {p d u w : ℝ} {G : ℝ → ℝ}

theorem no_jump (hp : 0 < p) (hu : 0 ≤ u) (hd : d ∈ Ioo u w)
    (hc : Continuous G)
    (he : ∀ y ∈ Icc u w, G y * cutWeight d y = p/2 * |cutWeight d y|) : False := by
  have h₀ := hu.trans_lt hd.1
  have hl : EqOn G (fun _ => p/2) (Ioo u d) := by
    intro y hy
    have hy' : 0 < cutWeight d y := by
      unfold cutWeight
      rw [sub_pos,div_lt_iff₀ (by positivity : 0 < 2*d^2)]
      linarith [pow_lt_pow_left₀ hy.2 (hu.trans hy.1.le) (by decide : 2 ≠ 0)]
    have hh := he y ⟨hy.1.le,(hy.2.trans hd.2).le⟩
    rw [abs_of_pos hy'] at hh
    exact mul_right_cancel₀ hy'.ne' hh
  have hr : EqOn G (fun _ => -(p/2)) (Ioo d w) := by
    intro y hy
    have hy' : cutWeight d y < 0 := by
      unfold cutWeight
      rw [sub_neg,lt_div_iff₀ (by positivity : 0 < 2*d^2)]
      linarith [pow_lt_pow_left₀ hy.1 h₀.le (by decide : 2 ≠ 0)]
    have hh := he y ⟨(hd.1.trans hy.1).le,hy.2.le⟩
    rw [abs_of_neg hy',mul_neg,← neg_mul] at hh
    exact mul_right_cancel₀ hy'.ne hh
  have hL := hl.closure hc continuous_const
  have hR := hr.closure hc continuous_const
  rw [closure_Ioo hd.1.ne] at hL
  rw [closure_Ioo hd.2.ne] at hR
  have h₁ : G d = p/2 := hL (right_mem_Icc.mpr hd.1.le)
  have h₂ : G d = -(p/2) := hR (left_mem_Icc.mpr hd.2.le)
  linarith

theorem strict_one_side (hp : 0 < p) (hu : 0 ≤ u) (hd : d ∈ Ioo u w)
    (hc : Continuous G) (hg : ∀ y, |G y| ≤ p/2) :
    (∫ y in u..w, G y * cutWeight d y) < ∫ y in u..w, p/2 * |cutWeight d y| := by
  have he (y : ℝ) : G y * cutWeight d y ≤ p/2 * |cutWeight d y| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg y) (abs_nonneg _)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (hd.1.trans hd.2) (hc.mul (weight_cont d)).continuousOn
    (continuous_const.mul (weight_cont d).abs).continuousOn (fun y _ => he y)
  by_contra! h
  exact no_jump hp hu hd hc (fun y hy => (he y).antisymm (h y hy))

theorem strict_weight (hp : 0 < p) (hu : 0 ≤ u) (hd : d ∈ Ioo u w)
    (he : 2*d^3 = u^3+w^3) (hc : Continuous G) (hg : ∀ y, |G y| ≤ p/2) :
    |∫ y in u..w, G y * cutWeight d y| < p/2 * (d-(u+w)/2) := by
  rw [← weight_variation hu hd he,← intervalIntegral.integral_const_mul,abs_lt]
  refine ⟨?_,strict_one_side hp hu hd hc hg⟩
  have h := strict_one_side hp hu hd hc.neg (fun y => by simpa using hg y)
  simp only [Pi.neg_apply,neg_mul,intervalIntegral.integral_neg] at h
  linarith

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.no_jump
#print axioms Kasumi.Impact.Atlas.Cylinder.strict_one_side
#print axioms Kasumi.Impact.Atlas.Cylinder.strict_weight
