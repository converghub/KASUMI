import ImpactConeCombine

/-! Back substitution including an empty system, vanished coefficients, and the case without an upper bound. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]


variable [DecidableEq I]

theorem back {a b : I → K} (h : ∀ ik, 0 ≤ pair (cancel a ik) b) :
    ∃ x : K, 0 ≤ x ∧ ∀ i, x*a i ≤ b i := by
  classical
  let f (i : I) := if a i < 0 then b i/a i else 0
  let s := insert (0:K) (univ.image f)
  have hz : 0 ∈ s := mem_insert_self _ _
  have hn : s.Nonempty := ⟨0,hz⟩
  refine ⟨s.max' hn,le_max' s _ hz,fun k => ?_⟩
  rcases lt_or_ge (a k) 0 with hk|hk
  · rw [←div_le_iff_of_neg hk]
    have he := le_max' s (f k) (mem_insert_of_mem (mem_image_of_mem f (mem_univ k)))
    simpa only [f,if_pos hk] using he
  have hb := h (k,k)
  rw [single _ _ hk] at hb
  have hh (u) (hu : u ∈ s) : u*a k ≤ b k := by
    rcases mem_insert.mp hu with rfl|hu
    · rwa [zero_mul]
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    unfold f
    split
    · next hi =>
        have he := h (i,k)
        rw [opposite _ _ hi hk] at he
        rw [div_mul_eq_mul_div,div_le_iff_of_neg hi]
        linarith only [he]
    rwa [zero_mul]
  exact hh _ (max'_mem s hn)

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.back
