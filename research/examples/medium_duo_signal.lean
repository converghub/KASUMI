import medium_duo
import medium_release

/-! A nonzero initial acceleration in a measured direction fixes the sign
of both the velocity and the displacement for sufficiently small positive times. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Filter
open scoped RealInnerProductSpace Topology

variable {q v : ℝ → Duo} {a : Duo}

theorem response (hq : ∀ t : ℝ, 0 ≤ t → HasDerivAt q (v t) t)
    (hv : v 0 = 0) (ha : HasDerivAt v a 0) (w : Duo) (hw : ⟪w,a⟫ < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪w,q t⟫ < ⟪w,q 0⟫ ∧ ⟪w,v t⟫ < 0 := by
  have hd : HasDerivAt (fun s => ⟪w,v s⟫) ⟪w,a⟫ 0 :=
    (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 ha
  obtain ⟨r, hr, hn⟩ := below_zero hd (by simp [hv]) hw
  have dq (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun u => ⟪w,q u⟫) ⟪w,v s⟫ s :=
    (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s (hq s hs)
  have hm : StrictAntiOn (fun s => ⟪w,q s⟫) (Ico 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico 0 r)
    · exact fun s hs => (dq s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      rw [(dq s hs.1.le).deriv]
      exact hn s hs
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r, hr, fun t ht => ?_⟩
  exact ⟨hm ⟨le_rfl, hr⟩ ⟨ht.1.le, ht.2⟩ ht.1, hn t ht⟩

theorem response_pos (hq : ∀ t : ℝ, 0 ≤ t → HasDerivAt q (v t) t)
    (hv : v 0 = 0) (ha : HasDerivAt v a 0) (w : Duo) (hw : 0 < ⟪w,a⟫) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪w,q 0⟫ < ⟪w,q t⟫ ∧ 0 < ⟪w,v t⟫ := by
  simpa only [inner_neg_left, neg_lt_neg_iff, neg_lt_zero] using
    response hq hv ha (-w) (by rwa [inner_neg_left, neg_lt_zero])

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.response
#print axioms Kasumi.FreeBoundary.Medium.response_pos
