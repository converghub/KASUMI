import medium_tail_ritz

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Set

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The ambient ODE stays in the trial space when its velocity does.
The assertion also covers an interval consisting of a single point. -/
theorem curve_mem {V : Submodule ℝ H} [FiniteDimensional ℝ V]
    {T : ℝ} {x d : ℝ → H} (h0 : x 0 ∈ V)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt x (d t) t)
    (hv : ∀ t ∈ Icc 0 T, d t ∈ V) : ∀ t ∈ Icc 0 T, x t ∈ V := by
  let P : H →L[ℝ] H := V.subtypeL.comp V.orthogonalProjection
  have fixed {u : H} : P u = u ↔ u ∈ V := V.orthogonalProjection_eq_self_iff
  let f (s : ℝ) := P (x s) - x s
  have hf (s) (hs : s ∈ Icc 0 T) : HasDerivAt f 0 s := by
    have ha := (P.hasFDerivAt.comp_hasDerivAt s (hd s hs)).sub (hd s hs)
    exact ha.congr_deriv (sub_eq_zero.mpr (fixed.mpr (hv s hs)))
  intro t ht
  have hz : f 0 = 0 := sub_eq_zero.mpr (fixed.mpr h0)
  have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hf s hs).differentiableAt)
    (C:=0) (fun s hs => by rw [(hf s hs).deriv,norm_zero])
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [hz,sub_zero,zero_mul] at h
  exact fixed.mp (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _))))

variable [CompleteSpace H]

/-- All retained momentum tests determine exactly one acceleration in V. -/
theorem ritz_unique (S : System H) (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    {a b : H} (ha : a ∈ V) (hw : ∀ w ∈ V, bilinear S.inertia a w = bilinear S.inertia b w) :
    a = ritz S V b := by
  have hu := V.sub_mem ha (ritz_mem S V b)
  have h : ‖a - ritz S V b‖ ≤ ritzFactor S * ‖(0 : H)‖ := by
    apply ritz_control
    rw [← op_apply,← op_apply,map_sub (operator S.inertia),map_zero,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.sub_apply,op_apply,op_apply,hw _ hu,ritz_test S V b hu,sub_self]
  rw [norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.curve_mem
#print axioms Kasumi.FreeBoundary.Medium.Tail.ritz_unique
