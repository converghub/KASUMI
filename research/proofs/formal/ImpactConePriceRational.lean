import ImpactConePriceField

/-! Exact rational certificates for comparison with an arbitrary threshold in K. Equality with the price can certify a strict inequality through one positively priced open coordinate. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → ℚ} {y r w : I → ℚ} {u d x z : J → ℚ} {t B : ℚ}


variable {C : K}

theorem rational_upper_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) :
    C ∈ upperBounds (extended K lo hi y r d u) ↔
      ∃ w, (∀ j, u j ≤ cost lo hi w j) ∧ ↑(cap y r w) ≤ C := by
  constructor
  · intro hb
    obtain ⟨_,w,_,_,hw,he,_,_,hc⟩ := rational_optimum hle hr hd h hb
    exact ⟨w,hw,by rwa [←he]⟩
  rintro ⟨w,hw,hc⟩ _ ⟨x,hx,he,rfl⟩
  have hl : ∀ j i, liftM K lo j i ≤ liftM K hi j i :=
    fun j i => Rat.cast_le.mpr (hle j i)
  have hp := bound hl (fun j => (hx j).1) he (cast_support hw)
  rw [cast_cap] at hp
  exact hp.trans hc

theorem rational_strict_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) :
    (∀ c ∈ extended K lo hi y r d u, c < C) ↔
      ∃ w, (∀ j, u j ≤ cost lo hi w j) ∧ ↑(cap y r w) ≤ C ∧
        (↑(cap y r w) = C → ∃ j, 0 < d j ∧ u j < cost lo hi w j) := by
  constructor
  · intro hb
    have hc : C ∈ upperBounds (extended K lo hi y r d u) := fun {_} he => (hb _ he).le
    obtain ⟨x,w,_,_,hw,he,hh,_,hp⟩ := rational_optimum hle hr hd h hc
    rcases hp.eq_or_lt with heq|hlt
    · subst C
      have hn : pair u x ∉ Values lo hi y r d u :=
        fun hv => lt_irrefl _ (hb _ ((cast_values (K:=K) hd).mpr hv))
      obtain ⟨v,hv,hc,hs⟩ := (unattained_iff hle hr hd h hh).mp hn
      exact ⟨v,hv,by rw [hc],fun _ => hs⟩
    rw [he] at hlt
    exact ⟨w,hw,hlt.le,fun hh => (hlt.ne hh).elim⟩
  rintro ⟨w,hw,hc,hs⟩ c ht
  have hb : c ≤ ↑(cap y r w) := (rational_upper_iff hle hr hd h).mpr ⟨w,hw,le_rfl⟩ ht
  apply (hb.trans hc).lt_of_ne
  intro he
  have hh := le_antisymm hc (he.ge.trans hb)
  have hv := hs hh
  rw [he,←hh] at ht
  have hh' := (cast_values hd).mp ht
  obtain ⟨z,hz,ha,ha'⟩ := hh'
  have hr' : cap y r w < cap y r w + ∑ j, d j*(cost lo hi w j-u j) :=
    lt_add_of_pos_right _ ((reduced hd hw).mpr hv)
  exact ((strict_upper_iff hle hr hd h).mpr ⟨w,hw,le_rfl,hr'⟩ z hz ha).ne ha'

theorem rational_lub_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) :
    IsLUB (extended K lo hi y r d u) C ↔
      ∃ t : ℚ, ↑t = C ∧ IsLUB (Values lo hi y r d u) t ∧
        (C ∈ extended K lo hi y r d u ↔ t ∈ Values lo hi y r d u) := by
  constructor
  · intro hh
    obtain ⟨x,_,_,_,_,_,hl,hk,_⟩ := rational_optimum hle hr hd h hh.1
    have he := hk.unique hh
    exact ⟨_,he,hl,by rw [←he]; exact cast_values hd⟩
  rintro ⟨t,rfl,hl,_⟩
  obtain ⟨x,w,hx,he,hw,rfl,hh⟩ := (isLUB_iff hle hr hd h).mp hl
  exact cast_optimum hle hd h hx he hw hh.symm

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.rational_upper_iff
#print axioms Kasumi.Impact.Cone.Price.rational_strict_iff
#print axioms Kasumi.Impact.Cone.Price.rational_lub_iff
