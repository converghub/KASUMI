import ImpactConePriceCenter

/-! A closed candidate and a price need only pass finite inequalities and one equality. Their matching is necessary and sufficient for a sharp single-sided bound. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → K} {y r w : I → K} {u d x z : J → K} {t B : K}

variable {a b : J → K} {c R L U : K}


def Match (lo hi : J → I → K) (y r : I → K) (u x : J → K) (w : I → K) :=
  (∀ j, 0 ≤ x j) ∧ Within lo hi y r x ∧
    (∀ j, u j ≤ cost lo hi w j) ∧ pair u x = cap y r w

theorem match_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) :
    IsLUB (Values lo hi y r d u) B ↔ ∃ x w, Match lo hi y r u x w ∧ cap y r w = B := by
  rw [Values,isLUB_iff hle hr hd h]
  constructor
  · rintro ⟨x,w,hx,he,hw,hp,hc⟩
    exact ⟨x,w,⟨hx,he,hw,hp.trans hc.symm⟩,hc⟩
  rintro ⟨x,w,⟨hx,he,hw,hp⟩,hc⟩
  exact ⟨x,w,hx,he,hw,hp.trans hc,hc⟩

theorem finite_match (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d)
    (hb : ∀ z, Pattern d z → Within lo hi y r z → pair u z ≤ B) :
    ∃ x w, Match lo hi y r u x w ∧ cap y r w ≤ B := by
  obtain ⟨x,w,hx,he,hw,hp,hc,_⟩ := optimum hle hr hd h hb
  exact ⟨x,w,⟨hx,he,hw,hp⟩,hc⟩

theorem paired (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) (hab : ∀ j, a j ≤ b j)
    (hh : Protects lo hi y r d a b c R) :
    ∃ x z v w, Match lo hi y r (-a) x v ∧ Match lo hi y r b z w ∧
      let lower := cap y r v
      let upper := cap y r w
      0 ≤ radius lower upper ∧
      ∀ c' R', Protects lo hi y r d a b c' R' ↔
        radius lower upper + |c'-center lower upper| ≤ R' := by
  obtain ⟨hl,hu⟩ := (limits_iff hab).mp hh
  obtain ⟨x,v,hv,_⟩ := finite_match hle hr hd h hl
  obtain ⟨z,w,hw,_⟩ := finite_match hle hr hd h hu
  have hL := (match_iff hle hr hd h).mpr ⟨x,v,hv,rfl⟩
  have hU := (match_iff hle hr hd h).mpr ⟨z,w,hw,rfl⟩
  refine ⟨x,z,v,w,hv,hw,?_,fun _ _ => price_iff hab hL hU⟩
  obtain ⟨s,hs,he⟩ := outer_iff.mp h
  exact (abs_nonneg _).trans ((minimax hab hL hU).1 s hs he a (fun j => ⟨le_rfl,hab j⟩))

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.match_iff
#print axioms Kasumi.Impact.Cone.Price.finite_match
#print axioms Kasumi.Impact.Cone.Price.paired
