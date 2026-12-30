import ImpactConePriceLevel

/-! Every value between two permitted observations is attained, even when some coordinates must be positive. In particular exclusion of a level is always witnessed from one side. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → K} {y r w : I → K} {u d x z : J → K} {t B : K}


omit [Fintype I] in
theorem convex (ha : t ∈ Values lo hi y r d u) (hb : B ∈ Values lo hi y r d u)
    {q : K} (ht : t ≤ q) (hq : q ≤ B) : q ∈ Values lo hi y r d u := by
  rcases ht.eq_or_lt with he|hl
  · rwa [←he]
  obtain ⟨x,hx,he,rfl⟩ := ha
  obtain ⟨z,hz,hf,rfl⟩ := hb
  let a := (q-pair u x)/(pair u z-pair u x)
  have hd := sub_pos.mpr (hl.trans_le hq)
  have hp : 0 < a := div_pos (sub_pos.mpr hl) hd
  have hu : a ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hq _)
  have hw := sub_nonneg.mpr hu
  let w : J → K := fun j => (1-a)*x j+a*z j
  have hg (A : J → I × Bool → K) (i : I × Bool) :
      act univ A w i = (1-a)*act univ A x i+a*act univ A z i := by
    simp only [act,w,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  refine ⟨w,fun j => ?_,rows_iff.mp (fun i => ?_),?_⟩
  · have hm := mul_nonneg hw (hx j).1
    exact ⟨add_nonneg hm (mul_nonneg hp.le (hz j).1),
      fun hh => add_pos_of_nonneg_of_pos hm (mul_pos hp ((hz j).2 hh))⟩
  · rw [hg]
    have hv := rows_iff.mpr he i
    have hv' := rows_iff.mpr hf i
    linarith only [mul_le_mul_of_nonneg_left hv hw,mul_le_mul_of_nonneg_left hv' hp.le]
  have hc : pair u w = (1-a)*pair u x+a*pair u z := by
    simp only [pair,w,mul_add,sum_add_distrib,mul_sum,mul_left_comm a,mul_left_comm (1-a)]
  have h : a*(pair u z-pair u x) = q-pair u x := div_mul_cancel₀ _ hd.ne'
  linarith only [hc,h]

omit [Fintype I] in
theorem outside :
    t ∉ Values lo hi y r d u ↔
      (∀ x, Pattern d x → Within lo hi y r x → pair u x < t) ∨
      (∀ x, Pattern d x → Within lo hi y r x → pair (-u) x < -t) := by
  constructor
  · intro hn
    by_contra! ha
    obtain ⟨⟨x,hx,he,hu⟩,⟨z,hz,hf,hv⟩⟩ := ha
    rw [pair_negative,neg_le_neg_iff] at hv
    exact hn (convex ⟨z,hz,hf,rfl⟩ ⟨x,hx,he,rfl⟩ hv hu)
  rintro (h|h) ⟨x,hx,he,rfl⟩
  · exact lt_irrefl _ (h x hx he)
  exact (h x hx he).ne (pair_negative _ _)

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.convex
#print axioms Kasumi.Impact.Cone.Price.outside
