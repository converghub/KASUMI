import ImpactConePriceWitness
import ImpactConePriceRational

/-! Certify a printed center and radius solely with rational observation weights. Physical data may range over K, including all reals in each coefficient interval. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → ℚ} {y r w : I → ℚ} {u d x z : J → ℚ} {t B : ℚ}

variable {a b : J → ℚ} {c R : K}


omit [Fintype J] [LinearOrder K] [IsStrictOrderedRing K] in
theorem cast_negative (a : J → ℚ) : -liftV K a = liftV K (-a) := by
  funext j
  simp only [liftV,Pi.neg_apply,Rat.cast_neg]

omit [Fintype I] [IsStrictOrderedRing K] in
theorem extended_bound_iff :
    c ∈ upperBounds (extended K lo hi y r d u) ↔
      ∀ x, Pattern (liftV K d) x → Within (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) x →
        pair (liftV K u) x ≤ c := by
  constructor
  · exact fun h x hx he => h ⟨x,hx,he,rfl⟩
  rintro h _ ⟨x,hx,he,rfl⟩
  exact h x hx he

omit [Fintype I] in
theorem extended_limits (hab : ∀ j, a j ≤ b j) :
    Protects (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) (liftV K d)
      (liftV K a) (liftV K b) c R ↔
       R-c ∈ upperBounds (extended K lo hi y r d (-a)) ∧
       R+c ∈ upperBounds (extended K lo hi y r d b) := by
  have hl : ∀ j, liftV K a j ≤ liftV K b j := fun j => Rat.cast_le.mpr (hab j)
  rw [limits_iff hl,cast_negative,extended_bound_iff,extended_bound_iff]

theorem rational_radius_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) (hab : ∀ j, a j ≤ b j) :
    Protects (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) (liftV K d)
      (liftV K a) (liftV K b) c R ↔
      (∃ w, (∀ j, -a j ≤ cost lo hi w j) ∧ ↑(cap y r w) ≤ R-c) ∧
      (∃ w, (∀ j, b j ≤ cost lo hi w j) ∧ ↑(cap y r w) ≤ R+c) := by
  rw [extended_limits hab,rational_upper_iff hle hr hd h,rational_upper_iff hle hr hd h]
  rfl

theorem rational_match (hle : ∀ j i, lo j i ≤ hi j i) (hd : ∀ j, 0 ≤ d j)
    (h : Outer lo hi y r d) (hw : Match lo hi y r u x w) :
    IsLUB (extended K lo hi y r d u) ↑(cap y r w) := by
  obtain ⟨hx,he,hv,hc⟩ := hw
  rw [←hc]
  exact cast_optimum hle hd h hx he hv hc

theorem rational_finite (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d)
    (hb : c ∈ upperBounds (extended K lo hi y r d u)) :
    ∃ x w, Match lo hi y r u x w := by
  obtain ⟨x,w,hx,he,hw,hc,_⟩ := rational_optimum hle hr hd h hb
  exact ⟨x,w,hx,he,hw,hc⟩

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.cast_negative
#print axioms Kasumi.Impact.Cone.Price.extended_bound_iff
#print axioms Kasumi.Impact.Cone.Price.extended_limits
#print axioms Kasumi.Impact.Cone.Price.rational_radius_iff
#print axioms Kasumi.Impact.Cone.Price.rational_match
#print axioms Kasumi.Impact.Cone.Price.rational_finite
