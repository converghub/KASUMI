import ImpactFluxModulus

/-! Degree-n positive Taylor bounds on the full closed interval, with the best constant forced by the strong shock limit. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


theorem anchor_step (α w : ℝ) (n : ℕ) :
    anchor α (n+1) w = poly α n w+coeff α n*w^(n+1) := by
  rw [poly,anchor,anchor,series,pow_succ]
  ring

theorem taylor (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (n : ℕ) :
    closed α w - poly α n w ∈ Icc 0 (coeff α n * w^(n+1)) := by
  refine ⟨(difference ha hw n).1,?_⟩
  have hu := (difference ha hw (n+1)).2
  rw [poly,anchor_step] at hu
  linarith only [hu]

theorem best_taylor (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (b : ℝ) :
    (∀ w ∈ Icc (0:ℝ) 1, closed α w - poly α n w ≤ b*w^(n+1)) ↔ coeff α n ≤ b := by
  constructor
  · intro h
    have he := h 1 ⟨zero_le_one,le_rfl⟩
    simpa only [closed_end,poly_end,sub_sub_cancel,one_pow,mul_one] using he
  intro h w hw
  exact (taylor ha hw n).2.trans (mul_le_mul_of_nonneg_right h (pow_nonneg hw.1 _))

theorem linear_error (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    closed α w ≤ 1+(1-α/2)*w+(1+α/2)*w^2 := by
  have he := (taylor ha hw 1).2
  rw [poly_step,poly_zero,weight_zero,pow_one,
    show coeff α 1 = 1+α/2 by norm_num [coeff,rate]; ring] at he
  linarith only [he]

theorem sharp_slope (ha : α ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    (∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo u 1,
      b*(v-u) ≤ value α v-value α u) ↔ b ≤ 1-α/2 := by
  constructor
  · intro h
    by_contra! hb
    obtain ⟨v,hv,hv'⟩ := exists_between
      (lt_min (show (0:ℝ) < 1 by norm_num) (div_pos (sub_pos.mpr hb) (show (0:ℝ) < 4 by norm_num)))
    obtain ⟨hv1,hv2⟩ := lt_min_iff.mp hv'
    have hu : v/2 ∈ Ioo (0:ℝ) 1 := ⟨by positivity,by linarith⟩
    have he := h (v/2) hu v ⟨by linarith,hv1⟩
    have h₁ := linear_error ha (show v ∈ Icc (0:ℝ) 1 from ⟨hv.le,hv1.le⟩)
    have h₂ := slope_lower ha le_rfl hu.2.le hu.1.le
    rw [closed,if_neg hv.ne'] at h₁
    rw [closed_start,closed,if_neg hu.1.ne'] at h₂
    nlinarith only [he,h₁,h₂,mul_lt_mul_of_pos_right hv2 hv,
      mul_lt_mul_of_pos_right ha.2 (sq_pos_of_pos hv)]
  intro h u hu v hv
  have he := slope_lower ha hu.1.le hv.2.le hv.1.le
  rw [closed,if_neg (hu.1.trans hv.1).ne',closed,if_neg hu.1.ne'] at he
  exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hv.1.le)).trans he

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.anchor_step
#print axioms Kasumi.Impact.CubicFlux.taylor
#print axioms Kasumi.Impact.CubicFlux.best_taylor
#print axioms Kasumi.Impact.CubicFlux.linear_error
#print axioms Kasumi.Impact.CubicFlux.sharp_slope
