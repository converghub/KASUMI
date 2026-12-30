import ImpactConePriceNormalize

/-! A maximizer on the nonnegative orthant is sharp for every nonempty choice of open coordinate faces. No completeness or order density of the rational numbers in K is needed. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : J → I → K} {b v : I → K} {u d x z : J → K} {t B : K}


theorem raw_optimum (hf : Fits A b d)
    (hb : ∀ x, Pattern d x → Rows A b x → pair u x ≤ B) :
    ∃ x v, (∀ j, 0 ≤ x j) ∧ Rows A b x ∧ Supports A u v ∧ pair u x = pair v b := by
  obtain ⟨x,hx,he⟩ := hf
  refine strong ⟨x,fun j => (hx j).1,he⟩ ?_
  rintro ⟨z,hz⟩
  obtain ⟨w,hw,ha,hh⟩ := large hx he hz B
  exact not_le.mpr hh (hb w hw ha)

theorem approximate (hd : ∀ j, 0 ≤ d j) (hf : Fits A b d)
    (hx : ∀ j, 0 ≤ x j) (he : Rows A b x) (ht : t < pair u x) :
    ∃ z, Pattern d z ∧ Rows A b z ∧ t < pair u z := by
  by_contra hn
  obtain ⟨B,htB,hB⟩ := exists_between ht
  have hb : ∀ z, Pattern d z → Rows A b z → pair u z < B := by
    intro z hz ha
    exact lt_of_le_of_lt (le_of_not_gt fun h => hn ⟨z,hz,ha,h⟩) htB
  obtain ⟨v,hv,ha,_⟩ := (raw_strict_iff hd hf).mp hb
  exact not_le.mpr hB ((weak hx he hv).trans ha)

theorem closed_upper (hd : ∀ j, 0 ≤ d j) (hf : Fits A b d)
    (hb : ∀ x, Pattern d x → Rows A b x → pair u x ≤ B)
    (hx : ∀ j, 0 ≤ x j) (he : Rows A b x) : pair u x ≤ B := by
  by_contra! h
  obtain ⟨z,hz,ha,ht⟩ := approximate hd hf hx he h
  exact not_le.mpr ht (hb z hz ha)

theorem raw_upper_iff (hd : ∀ j, 0 ≤ d j) (hf : Fits A b d) :
    (∀ x, Pattern d x → Rows A b x → pair u x ≤ B) ↔
      ∃ v, Supports A u v ∧ pair v b ≤ B := by
  constructor
  · intro hb
    obtain ⟨x,v,hx,he,hv,hh⟩ := raw_optimum hf hb
    exact ⟨v,hv,hh.symm.le.trans (closed_upper hd hf hb hx he)⟩
  exact fun ⟨_,hv,hb⟩ _ hx he => (weak (fun j => (hx j).1) he hv).trans hb

theorem raw_unbounded_iff (hf : Fits A b d) :
    (∀ B, ∃ x, Pattern d x ∧ Rows A b x ∧ B < pair u x) ↔ ∃ z, Ray A u z := by
  obtain ⟨x,hx,he⟩ := hf
  constructor
  · intro hu
    by_contra hn
    obtain ⟨_,v,_,_,hv,_⟩ := strong ⟨x,fun j => (hx j).1,he⟩ hn
    obtain ⟨z,hz,ha,hh⟩ := hu (pair v b)
    exact not_le.mpr hh (weak (fun j => (hz j).1) ha hv)
  exact fun ⟨_,hz⟩ => large hx he hz

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.raw_optimum
#print axioms Kasumi.Impact.Cone.Price.approximate
#print axioms Kasumi.Impact.Cone.Price.closed_upper
#print axioms Kasumi.Impact.Cone.Price.raw_upper_iff
#print axioms Kasumi.Impact.Cone.Price.raw_unbounded_iff
