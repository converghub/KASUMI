import medium_map
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Material Set
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A common bound on all three evaluations and their nine spatial derivatives. -/
def Bound (L : Kernel H) (K : Set Vec) (C : ℝ) : Prop :=
  0 < C ∧ ∀ i x, x ∈ K → ‖L.e i x‖ ≤ C ∧ ∀ j, ‖basis L x i j‖ ≤ C

theorem bound_exists (L : Kernel H) {K : Set Vec} (hk : IsCompact K) :
    ∃ C, Bound L K C := by
  have he : Continuous (fun x i => L.e i x) :=
    continuous_pi fun i => (L.smooth i).continuous
  have hf : Continuous (fun x i j => basis L x i j) :=
    continuous_pi fun i => continuous_pi fun j => (smooth_basis L i j).continuous
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn he.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 (max A B), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro i x hx
  constructor
  · exact (norm_le_pi_norm (fun a => L.e a x) i).trans
      ((hA x hx).trans ((le_max_left A B).trans (le_max_right _ _)))
  · intro j
    exact (norm_le_pi_norm (basis L x i) j).trans ((norm_le_pi_norm (basis L x) i).trans
      ((hB x hx).trans ((le_max_right A B).trans (le_max_right _ _))))

namespace Bound
variable {L : Kernel H} {K : Set Vec} {C : ℝ} {x y : Vec}

theorem displ (h : Bound L K C) (q r : H) (hx : x ∈ K) :
    ‖Medium.displ L q x - Medium.displ L r x‖ ≤ C * dist q r := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg h.1.le (norm_nonneg _))).mpr
  intro i
  change ‖⟪L.e i x,q⟫ - ⟪L.e i x,r⟫‖ ≤ _
  rw [← inner_sub_right,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (h.2 i x hx).1 (norm_nonneg _))

theorem grad (h : Bound L K C) (q r : H) (hx : x ∈ K) :
    ‖Medium.grad L q x - Medium.grad L r x‖ ≤ C * dist q r := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg h.1.le (norm_nonneg _))).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg h.1.le (norm_nonneg _))).mpr
  intro j
  change ‖⟪basis L x i j,q⟫ - ⟪basis L x i j,r⟫‖ ≤ _
  rw [← inner_sub_right,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((h.2 i x hx).2 j) (norm_nonneg _))

theorem place (h : Bound L K C) (q r : H) (hx : x ∈ K) :
    ‖Medium.place L q x - Medium.place L r x‖ ≤ C * dist q r := by
  rw [Medium.place, Medium.place, add_sub_add_left_eq_sub]
  exact h.displ q r hx

/-- The factor three converts the entrywise matrix bound to the operator norm
for the sup norm on reference coordinates. -/
theorem derivative (h : Bound L K C) (q : H) (hx : x ∈ K) :
    ‖fderiv ℝ (Medium.displ L q) x‖ ≤ 3 * C * ‖q‖ := by
  let D := fderiv ℝ (Medium.displ L q) x
  have hC := h.1
  refine ContinuousLinearMap.opNorm_le_bound D (by positivity) ?_
  intro v
  have hv : v = ∑ j : Axis, v j • (Pi.single j 1 : Vec) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have he : D v = ∑ j : Axis, v j • D (Pi.single j 1) := by
    conv => lhs; rw [hv]
    rw [map_sum]
    simp only [map_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Axis, ‖v‖ * (C * ‖q‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      refine mul_le_mul (norm_le_pi_norm v j) ?_ (norm_nonneg _) (norm_nonneg _)
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg h.1.le (norm_nonneg _))).mpr
      intro i
      change ‖spatial (Medium.displ L q) x i j‖ ≤ _
      rw [grad_displ]
      change ‖⟪basis L x i j,q⟫‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((h.2 i x hx).2 j) (norm_nonneg _))
    _ = _ := by rw [Fin.sum_univ_three]; ring

theorem separation (h : Bound L K C) (hc : Convex ℝ K) (q : H)
    (hx : x ∈ K) (hy : y ∈ K) :
    (1 - 3 * C * ‖q‖) * ‖x - y‖ ≤ ‖Medium.place L q x - Medium.place L q y‖ := by
  have hd : ∀ z ∈ K, DifferentiableAt ℝ (Medium.displ L q) z :=
    fun z _ => differentiableAt_pi.mpr fun i =>
      ((L.smooth i).differentiable (by norm_num) z).inner ℝ (differentiableAt_const _)
  have hs := hc.norm_image_sub_le_of_norm_fderiv_le hd (fun _ hz => h.derivative q hz) hy hx
  let d := Medium.displ L q
  have ht := norm_sub_le ((x+d x)-(y+d y)) (d x-d y)
  rw [show (x+d x)-(y+d y)-(d x-d y) = x-y by abel] at ht
  change (1 - 3 * C * ‖q‖) * ‖x - y‖ ≤ ‖(x+d x)-(y+d y)‖
  change ‖d x-d y‖ ≤ _ at hs
  linarith only [ht,hs]

theorem injective (h : Bound L K C) (hc : Convex ℝ K) {q : H}
    (hs : 3 * C * ‖q‖ < 1) : InjOn (Medium.place L q) K := by
  intro x hx y hy he
  have ht := h.separation hc q hx hy
  rw [he,sub_self,norm_zero] at ht
  by_contra hne
  exact (not_lt_of_ge ht)
    (mul_pos (sub_pos.mpr hs) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

end Bound
end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.bound_exists
#print axioms Kasumi.FreeBoundary.Medium.Bound.displ
#print axioms Kasumi.FreeBoundary.Medium.Bound.grad
#print axioms Kasumi.FreeBoundary.Medium.Bound.place
#print axioms Kasumi.FreeBoundary.Medium.Bound.derivative
#print axioms Kasumi.FreeBoundary.Medium.Bound.separation
#print axioms Kasumi.FreeBoundary.Medium.Bound.injective
