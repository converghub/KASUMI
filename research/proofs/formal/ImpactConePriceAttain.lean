import ImpactConePriceSharp

/-! An optimal signed price detects an excluded endpoint precisely when a mandatory variable has positive reduced cost. A single price with zero reduced costs is not enough to prove attainment. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → K} {y r w : I → K} {u d x z : J → K} {t B : K}


def Values (lo hi : J → I → K) (y r : I → K) (d u : J → K) : Set K :=
  {t | ∃ z, Pattern d z ∧ Within lo hi y r z ∧ pair u z = t}

omit [Fintype I] [IsStrictOrderedRing K] in
theorem misses_lub (hh : IsLUB (Values lo hi y r d u) B) :
    B ∉ Values lo hi y r d u ↔ ∀ z, Pattern d z → Within lo hi y r z → pair u z < B := by
  constructor
  · intro hn z hz he
    exact (show pair u z ≤ B from hh.1 ⟨z,hz,he,rfl⟩).lt_of_ne (fun h => hn ⟨z,hz,he,h⟩)
  rintro hb ⟨z,hz,he,rfl⟩
  exact lt_irrefl _ (hb z hz he)

theorem reduced (hd : ∀ j, 0 ≤ d j) (hw : ∀ j, u j ≤ cost lo hi w j) :
    0 < ∑ j, d j*(cost lo hi w j-u j) ↔ ∃ j, 0 < d j ∧ u j < cost lo hi w j := by
  have hh (j : J) := sub_nonneg.mpr (hw j)
  constructor
  · intro hs
    by_contra! hn
    apply not_le.mpr hs
    refine sum_nonpos fun j _ => ?_
    rcases (hd j).eq_or_lt with h|h
    · rw [←h,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hd j) (sub_nonpos.mpr (hn j h))
  rintro ⟨j,hj,hc⟩
  exact sum_pos' (fun k _ => mul_nonneg (hd k) (hh k))
    ⟨j,mem_univ _,mul_pos hj (sub_pos.mpr hc)⟩

theorem unattained_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) (hh : IsLUB (Values lo hi y r d u) B) :
    B ∉ Values lo hi y r d u ↔
      ∃ w, (∀ j, u j ≤ cost lo hi w j) ∧ cap y r w = B ∧
        ∃ j, 0 < d j ∧ u j < cost lo hi w j := by
  rw [misses_lub hh,strict_upper_iff hle hr hd h]
  constructor
  · rintro ⟨w,hw,hc,hs⟩
    have hb : B ≤ cap y r w := by
      apply hh.2
      rintro _ ⟨z,hz,he,rfl⟩
      exact bound hle (fun j => (hz j).1) he hw
    have he := le_antisymm hc hb
    rw [he,lt_add_iff_pos_right] at hs
    exact ⟨w,hw,he,(reduced hd hw).mp hs⟩
  rintro ⟨w,hw,hc,hs⟩
  refine ⟨w,hw,hc.le,?_⟩
  rw [hc,lt_add_iff_pos_right]
  exact (reduced hd hw).mpr hs

theorem attained_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) (hh : IsLUB (Values lo hi y r d u) B) :
    B ∈ Values lo hi y r d u ↔
      ∀ w, (∀ j, u j ≤ cost lo hi w j) → cap y r w = B →
        ∀ j, 0 < d j → u j = cost lo hi w j := by
  constructor
  · intro he w hw hc j hj
    exact le_antisymm (hw j) (le_of_not_gt fun hlt =>
      (unattained_iff hle hr hd h hh).mpr ⟨w,hw,hc,j,hj,hlt⟩ he)
  intro ha
  by_contra hn
  obtain ⟨w,hw,hc,j,hj,hlt⟩ := (unattained_iff hle hr hd h hh).mp hn
  exact hlt.ne (ha w hw hc j hj)

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.misses_lub
#print axioms Kasumi.Impact.Cone.Price.reduced
#print axioms Kasumi.Impact.Cone.Price.unattained_iff
#print axioms Kasumi.Impact.Cone.Price.attained_iff
