import ImpactFluxRemainder
import ImpactFluxRatios

/-! Continuing a calculation contracts the returned interval for any exponent, also when the coefficient ratios decrease. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


theorem estimate_antitone (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hw : w ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (he : t ≤ u) :
    estimate α n u w ≤ estimate α n t w := by
  have hz := denom_pos hu (Ioo_subset_Ico_self hw)
  have hp := mul_pos (coeff_pos (Ioo_subset_Icc_self ha) n) (pow_pos hw.1 n)
  have hh := denom_pos ht (Ioo_subset_Ico_self hw)
  unfold estimate
  apply sub_le_sub_left
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sub_nonneg.mpr hw.2.le)
  exact div_le_div_of_nonneg_left hp.le hz
    (sub_le_sub_left (mul_le_mul_of_nonneg_right he hw.1.le) _)

theorem improvement (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hw : w ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ c > (0:ℝ), estimate α (n+1) t w - estimate α n t w = c*(t-rate α n) := by
  have hz := denom_pos ht (Ioo_subset_Ico_self hw)
  have hp := coeff_pos (Ioo_subset_Icc_self ha) n
  have he := sub_pos.mpr hw.2
  have h := hw.1
  refine ⟨(1-w)*coeff α n*w^(n+1)/(1-t*w),by positivity,?_⟩
  rw [estimate,estimate,series,coeff,pow_succ]
  field_simp
  ring

theorem upper_rate_mem (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    max α (rate α n) ∈ Icc (0:ℝ) 1 :=
  ⟨ha.1.le.trans (le_max_left _ _),max_le ha.2.le (rate_mem (Ioo_subset_Icc_self ha) n).2.le⟩

theorem lower_rate_mem (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    min α (rate α n) ∈ Icc (0:ℝ) 1 :=
  ⟨le_min ha.1.le (rate_mem (Ioo_subset_Icc_self ha) n).1.le,(min_le_left _ _).trans ha.2.le⟩

theorem nested (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hw : w ∈ Ioo (0:ℝ) 1) :
    lowerFlux α n w ≤ lowerFlux α (n+1) w ∧ upperFlux α (n+1) w ≤ upperFlux α n w := by
  constructor
  · obtain ⟨c,hc,he⟩ := improvement ha n hw (upper_rate_mem ha n)
    have hn := sub_nonneg.mp ((mul_nonneg hc.le (sub_nonneg.mpr (le_max_right _ _))).trans he.ge)
    exact hn.trans (estimate_antitone ha (n+1) hw (upper_rate_mem ha (n+1))
      (upper_rate_mem ha n) (max_le (le_max_left _ _) (rate_le (le_max_left _ _) (le_max_right _ _))))
  obtain ⟨c,hc,he⟩ := improvement ha n hw (lower_rate_mem ha n)
  have hn := sub_nonpos.mp (he.le.trans (mul_nonpos_of_nonneg_of_nonpos hc.le
    (sub_nonpos.mpr (min_le_right _ _))))
  exact (estimate_antitone ha (n+1) hw (lower_rate_mem ha n) (lower_rate_mem ha (n+1))
    (le_min (min_le_left _ _) (rate_ge (min_le_left _ _) (min_le_right _ _)))).trans hn

theorem geometric_error (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hw : w ∈ Ioo (0:ℝ) 1) :
    upperFlux α n w - lowerFlux α n w ≤ 2*(common α*w)^n := by
  rw [mul_pow,← mul_assoc]
  exact (width_estimate ha n hw).trans
    (mul_le_mul_of_nonneg_right (geometric ha n) (pow_pos hw.1 n).le)

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.estimate_antitone
#print axioms Kasumi.Impact.CubicFlux.improvement
#print axioms Kasumi.Impact.CubicFlux.upper_rate_mem
#print axioms Kasumi.Impact.CubicFlux.lower_rate_mem
#print axioms Kasumi.Impact.CubicFlux.nested
#print axioms Kasumi.Impact.CubicFlux.geometric_error
