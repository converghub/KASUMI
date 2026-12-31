import ImpactCylinderRimMask

/-! Dominated convergence for actual smooth chamber widths. The finite
endpoint set need not satisfy the pointwise limits of the open pieces. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


open scoped Topology

variable {p x y z t : ℝ} {F : ℕ → ℝ → ℝ}

theorem cut_piece (hp : 0 < p) (h : Pattern F x y z t) {a b k : ℝ}
    (hab : a < b) (he : ∀ u ∈ Ioo a b, ∀ᶠ n : ℕ in atTop, F n u = k) (m : ℕ) :
    Tendsto (fun n => ∫ u in a..b, (cutLens hp h n).span u * u^m) atTop
      (𝓝 ((1+p*k) * ((b^(m+1)-a^(m+1))/(m+1:ℝ)))) := by
  rw [← polynomial_integral,← intervalIntegral.integral_const_mul]
  have hc : Continuous fun u : ℝ => (1+p)*|u^m| := by fun_prop
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (f:=fun u => (1+p*k)*u^m) (F:=fun n u => (cutLens hp h n).span u * u^m)
    (fun u => (1+p)*|u^m|) ?_ ?_ (hc.intervalIntegrable _ _) ?_
  · exact Eventually.of_forall fun n =>
      ((cutLens hp h n).smooth.continuous.mul (show Continuous fun u : ℝ => u^m from
        continuous_id.pow _)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun u _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos ((cutLens hp h n).positive u)]
      exact mul_le_mul_of_nonneg_right (cut_cap hp h n u).2 (abs_nonneg _)
  rw [uIoc_of_le hab.le]
  have hn : ∀ᵐ u : ℝ, u ≠ b := by simp [ae_iff]
  filter_upwards [hn] with u hu
  intro hi
  exact tendsto_const_nhds.congr' ((he u ⟨hi.1,lt_of_le_of_ne hi.2 hu⟩).mono
    fun n hn => by simp [cutLens,hn])

theorem cut_join (hp : 0 < p) (h : Pattern F x y z t) {a b d k l : ℝ}
    (hd : d ∈ Ioo a b)
    (h₁ : ∀ u ∈ Ioo a d, ∀ᶠ n : ℕ in atTop, F n u = k)
    (h₂ : ∀ u ∈ Ioo d b, ∀ᶠ n : ℕ in atTop, F n u = l) (m : ℕ) :
    Tendsto (fun n => ∫ u in a..b, (cutLens hp h n).span u * u^m) atTop
      (𝓝 ((1+p*k)*((d^(m+1)-a^(m+1))/(m+1:ℝ)) +
        (1+p*l)*((b^(m+1)-d^(m+1))/(m+1:ℝ)))) := by
  have he := (cut_piece hp h hd.1 h₁ m).add (cut_piece hp h hd.2 h₂ m)
  refine he.congr' (Eventually.of_forall fun n => ?_)
  have hc : Continuous fun u => (cutLens hp h n).span u * u^m :=
    (cutLens hp h n).smooth.continuous.mul (continuous_id.pow _)
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.cut_piece
#print axioms Kasumi.Impact.Atlas.Cylinder.cut_join
