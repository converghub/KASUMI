import MedianHeatTangent
import MedianHeatMinimax

/-! A Lipschitz estimate on the optimal value establishes continuity even where the selected split reaches an endpoint. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
variable {A : Range}

theorem span_change (hc : 0<c) (hq : q∈Icc (0:ℝ) 1)
    (hx : 0≤x) (h : x≤y) (hy : y≤1) :
    span c q y-span c q x≤(y-x)*kernel c c 0 := by
  have hx₁ : x∈Icc (0:ℝ) 1 := ⟨hx,h.trans hy⟩
  have hy₁ : y∈Icc (0:ℝ) 1 := ⟨hx.trans h,hy⟩
  have hs := sub_nonneg.mpr h
  have hp := sub_nonneg.mpr hq.2
  have hu := mul_le_of_le_one_right hq.1 (show 1-q≤1 by linarith only [hq.1])
  have hm := secant_le hc hq hx₁ hx₁ hx₁ hy₁ le_rfl h
  rw [quotient hc hq hx₁ hy₁]
  apply le_trans (mul_le_mul_of_nonneg_left (hm.trans (score_ceiling hc hq hx₁))
    (mul_nonneg (mul_nonneg hq.1 hp) hs))
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs (hu.trans hq.2))
    (kernel_pos hc hc le_rfl).le

theorem peak_change (hc : 0<c) (hx : 0≤x) (h : x≤y) (hy : y≤1/2) :
    peak c y-peak c x≤(y-x)*kernel c c 0 := by
  have hb := root_range ⟨hx.trans h,hy⟩ (split_root hc ⟨hx.trans h,hy⟩)
  have he := span_change hc hb hx h (by linarith only [hy])
  rw [symmetry c _ y,symmetry c _ x] at he
  exact (sub_le_sub_left (fixed_optimum hc ⟨hx,h.trans hy⟩ hb) (peak c y)).trans he

theorem peak_continuous (hc : 0<c) : ContinuousOn (peak c) (Icc (0:ℝ) (1/2)) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  have hk := kernel_pos hc hc (le_refl (0:ℝ))
  refine ⟨ε/kernel c c 0,div_pos he hk,fun y hy h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  have hs := (lt_div_iff₀ hk).mp h
  rcases le_total x y with hz|hz
  · rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr (peak_mono hc hx.1 hz hy.2))]
    exact (peak_change hc hx.1 hz hy.2).trans_lt hs
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hz)] at hs
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (peak_mono hc hy.1 hz hx.2))]
  exact (peak_change hc hy.1 hz hx.2).trans_lt hs

theorem risk_continuous (ha : A.lo<A.hi) (t : ℝ) :
    ContinuousOn (risk A.lo A.hi t) (Icc (0:ℝ) (1/4)) := by
  have hf : Continuous (reach (K:=ℝ)) := by unfold reach;fun_prop
  have hg : MapsTo (reach (K:=ℝ)) (Icc (0:ℝ) (1/4)) (Icc (0:ℝ) (1/2)) := by
    intro x hx
    obtain ⟨hl,hu,_⟩ := reach_bounds hx.1
    exact ⟨hl,hu⟩
  exact continuousOn_const.mul (((peak_continuous (ratio_pos ha)).comp hf.continuousOn hg).div_const 2)

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.span_change
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.peak_change
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.peak_continuous
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.risk_continuous
