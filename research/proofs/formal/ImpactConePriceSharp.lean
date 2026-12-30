import ImpactConePriceBounds

/-! The closed maximizer and signed prices certify each other. Sharpness on the open faces means that any strictly smaller bound can be violated by a permitted state. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → K} {y r w : I → K} {u d x z : J → K} {t B : K}


theorem optimum (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d)
    (hb : ∀ z, Pattern d z → Within lo hi y r z → pair u z ≤ B) :
    ∃ x w, (∀ j, 0 ≤ x j) ∧ Within lo hi y r x ∧
      (∀ j, u j ≤ cost lo hi w j) ∧ pair u x = cap y r w ∧ cap y r w ≤ B ∧
      ∀ t, t < pair u x → ∃ z, Pattern d z ∧ Within lo hi y r z ∧ t < pair u z := by
  have hb' : ∀ z, Pattern d z → Rows (stack lo hi) (rhs y r) z → pair u z ≤ B :=
    fun z hz he => hb z hz (rows_iff.mp he)
  obtain ⟨x,v,hx,he,hv,hh⟩ := raw_optimum h hb'
  have ha := rows_iff.mp he
  have hw := compress_supports hle hv
  have hc := (compress_cap hr hv.1).trans hh.ge
  refine ⟨x,compress v,hx,ha,hw,le_antisymm (bound hle hx ha hw) hc,
    hc.trans (closed_upper hd h hb' hx he),?_⟩
  intro t ht
  obtain ⟨z,hz,hg,hu⟩ := approximate hd h hx he ht
  exact ⟨z,hz,rows_iff.mp hg,hu⟩

theorem witness (hle : ∀ j i, lo j i ≤ hi j i) (hd : ∀ j, 0 ≤ d j)
    (h : Outer lo hi y r d) (hx : ∀ j, 0 ≤ x j) (he : Within lo hi y r x)
    (hw : ∀ j, u j ≤ cost lo hi w j) (hh : pair u x = cap y r w) :
    (∀ B, (∀ z, Pattern d z → Within lo hi y r z → pair u z ≤ B) ↔ pair u x ≤ B) ∧
    ∀ v, (∀ j, u j ≤ cost lo hi v j) → cap y r w ≤ cap y r v := by
  refine ⟨fun B => ?_,fun v hv => hh.ge.trans (bound hle hx he hv)⟩
  constructor
  · intro hb
    exact closed_upper hd h (fun z hz hg => hb z hz (rows_iff.mp hg)) hx (rows_iff.mpr he)
  exact fun hb z hz hg => (bound hle (fun j => (hz j).1) hg hw).trans (hh.ge.trans hb)

theorem isLUB_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) :
    IsLUB {t | ∃ z, Pattern d z ∧ Within lo hi y r z ∧ pair u z = t} B ↔
    ∃ x w, (∀ j, 0 ≤ x j) ∧ Within lo hi y r x ∧
      (∀ j, u j ≤ cost lo hi w j) ∧ pair u x = B ∧ cap y r w = B := by
  constructor
  · intro hh
    have hb : ∀ z, Pattern d z → Within lo hi y r z → pair u z ≤ B :=
      fun z hz he => hh.1 ⟨z,hz,he,rfl⟩
    obtain ⟨x,w,hx,he,hw,hc,hu,_⟩ := optimum hle hr hd h hb
    have hl : B ≤ cap y r w := by
      apply hh.2
      rintro _ ⟨z,hz,hg,rfl⟩
      exact bound hle (fun j => (hz j).1) hg hw
    exact ⟨x,w,hx,he,hw,hc.trans (le_antisymm hu hl),le_antisymm hu hl⟩
  rintro ⟨x,w,hx,he,hw,rfl,hh⟩
  have hc := (witness hle hd h hx he hw hh.symm).1
  constructor
  · rintro _ ⟨z,hz,hg,rfl⟩
    exact (hc _).mpr le_rfl z hz hg
  exact fun t ht => (hc t).mp (fun z hz hg => ht ⟨z,hz,hg,rfl⟩)

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.optimum
#print axioms Kasumi.Impact.Cone.Price.witness
#print axioms Kasumi.Impact.Cone.Price.isLUB_iff
