import ImpactConePriceAttain

/-! Membership of a level in the attainable image is a finite system with two extra rows, also at an endpoint. This gives an exact decision on any ordered field extension of the rational data. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → K} {y r w : I → K} {u d x z : J → K} {t B : K}


omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pair_negative (u x : J → K) : pair (-u) x = -pair u x := by
  simp only [pair,Pi.neg_apply,neg_mul,sum_neg_distrib]

omit [Fintype I] [IsStrictOrderedRing K] in
theorem reflected (t : K) :
    t ∈ Values lo hi y r d u ↔ -t ∈ Values lo hi y r d (-u) := by
  simp only [Values,Set.mem_setOf_eq,pair_negative,neg_inj]

omit [Fintype I] in
theorem at_level :
    t ∈ Values lo hi y r d u ↔
    Fits (face (face (stack lo hi) u) (-u)) (level (level (rhs y r) t) (-t)) d := by
  constructor
  · rintro ⟨x,hx,he,rfl⟩
    refine ⟨x,hx,on_face.mpr ⟨on_face.mpr ⟨rows_iff.mpr he,le_rfl⟩,?_⟩⟩
    rw [pair_negative]
  rintro ⟨x,hx,he⟩
  obtain ⟨ha,hb⟩ := on_face.mp he
  obtain ⟨hc,hl⟩ := on_face.mp ha
  rw [pair_negative,neg_le_neg_iff] at hb
  exact ⟨x,hx,rows_iff.mp hc,le_antisymm hb hl⟩

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.pair_negative
#print axioms Kasumi.Impact.Cone.Price.reflected
#print axioms Kasumi.Impact.Cone.Price.at_level
