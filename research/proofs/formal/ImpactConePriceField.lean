import ImpactConePriceCast

/-! Rational rays and rational primal and dual witnesses remain exact over any ordered field extension. A bound in the extension may itself be irrational. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → ℚ} {y r w : I → ℚ} {u d x z : J → ℚ} {t B : ℚ}


def extended (K : Type) [Field K] [LinearOrder K] (lo hi : J → I → ℚ) (y r : I → ℚ)
    (d u : J → ℚ) :=
  Values (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) (liftV K d) (liftV K u)

omit [Fintype J] in
theorem cast_support (hw : ∀ j, u j ≤ cost lo hi w j) :
    ∀ j, liftV K u j ≤ cost (liftM K lo) (liftM K hi) (liftV K w) j := by
  intro j
  rw [cast_cost]
  exact Rat.cast_le.mpr (hw j)

omit [Fintype I] in
theorem cast_ray (hz : ∀ j, 0 ≤ z j) (he : Within lo hi 0 0 z) (ho : 0 < pair u z) :
    (∀ j, 0 ≤ liftV K z j) ∧ Within (liftM K lo) (liftM K hi) 0 0 (liftV K z) ∧
      0 < pair (liftV K u) (liftV K z) := by
  have hh : liftV K (0 : I → ℚ) = 0 := by funext i; simp [liftV]
  rw [cast_pair]
  exact ⟨fun j => Rat.cast_nonneg.mpr (hz j),by simpa only [hh] using (cast_within (K:=K)).mpr he,Rat.cast_pos.mpr ho⟩

theorem cast_optimum (hle : ∀ j i, lo j i ≤ hi j i) (hd : ∀ j, 0 ≤ d j)
    (h : Outer lo hi y r d) (hx : ∀ j, 0 ≤ x j) (he : Within lo hi y r x)
    (hw : ∀ j, u j ≤ cost lo hi w j) (hh : pair u x = cap y r w) :
    IsLUB (extended K lo hi y r d u) ↑(pair u x) := by
  have hl : ∀ j i, liftM K lo j i ≤ liftM K hi j i :=
    fun j i => Rat.cast_le.mpr (hle j i)
  have hc := (cast_outer (K:=K) hd).mpr h
  have ha := (witness (x:=liftV K x) hl (fun j => Rat.cast_nonneg.mpr (hd j)) hc
    (fun j => Rat.cast_nonneg.mpr (hx j)) (cast_within.mpr he) (cast_support hw)
    (by rw [cast_pair,cast_cap,hh])).1
  rw [←cast_pair]
  constructor
  · rintro _ ⟨z,hz,hg,rfl⟩
    exact (ha _).mpr le_rfl z hz hg
  exact fun t ht => (ha t).mp (fun z hz hg => ht ⟨z,hz,hg,rfl⟩)

theorem rational_optimum {C : K} (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d)
    (hb : C ∈ upperBounds (extended K lo hi y r d u)) :
    ∃ x w, (∀ j, 0 ≤ x j) ∧ Within lo hi y r x ∧ (∀ j, u j ≤ cost lo hi w j) ∧
      pair u x = cap y r w ∧ IsLUB (Values lo hi y r d u) (pair u x) ∧
      IsLUB (extended K lo hi y r d u) ↑(pair u x) ∧ ↑(pair u x) ≤ C := by
  have hu : ∃ q, ∀ z, Pattern d z → Within lo hi y r z → pair u z ≤ q := by
    by_contra! hn
    obtain ⟨z,hz,he,ho⟩ := (unbounded_iff h).mp hn
    have hh := (cast_outer (K:=K) hd).mpr h
    obtain ⟨x,hx,ha,hc⟩ := (unbounded_iff hh).mpr ⟨_,cast_ray hz he ho⟩ C
    exact not_le.mpr hc (hb ⟨x,hx,ha,rfl⟩)
  obtain ⟨_,hq⟩ := hu
  obtain ⟨x,w,hx,he,hw,hh,_⟩ := optimum hle hr hd h hq
  have hh' := cast_optimum (K:=K) hle hd h hx he hw hh
  exact ⟨x,w,hx,he,hw,hh,(isLUB_iff hle hr hd h).mpr ⟨x,w,hx,he,hw,rfl,hh.symm⟩,
    hh',hh'.2 hb⟩

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.cast_support
#print axioms Kasumi.Impact.Cone.Price.cast_ray
#print axioms Kasumi.Impact.Cone.Price.cast_optimum
#print axioms Kasumi.Impact.Cone.Price.rational_optimum
