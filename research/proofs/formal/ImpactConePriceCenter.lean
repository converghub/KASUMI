import ImpactConePriceRadius

/-! Here L denotes the signed price of the negative lower objective. Thus the closed range runs from −L to U. A printed center costs exactly its displacement from the minimax center. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → K} {y r w : I → K} {u d x z : J → K} {t B : K}

variable {a b : J → K} {c R L U : K}


def center (L U : K) := (U-L)/2
def radius (L U : K) := (U+L)/2

omit [IsStrictOrderedRing K] [Fintype I] in
theorem lub_bound (hh : IsLUB (Values lo hi y r d u) U) :
    (∀ z, Pattern d z → Within lo hi y r z → pair u z ≤ B) ↔ U ≤ B := by
  constructor
  · intro hb
    apply hh.2
    rintro _ ⟨z,hz,he,rfl⟩
    exact hb z hz he
  exact fun hb z hz he => (show pair u z ≤ U from hh.1 ⟨z,hz,he,rfl⟩).trans hb

omit [Fintype I] in
theorem price_iff (hab : ∀ j, a j ≤ b j) (hl : IsLUB (Values lo hi y r d (-a)) L)
    (hu : IsLUB (Values lo hi y r d b) U) :
    Protects lo hi y r d a b c R ↔ radius L U + |c-center L U| ≤ R := by
  rw [limits_iff hab,lub_bound hl,lub_bound hu,←le_sub_iff_add_le',abs_le,radius,center]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

omit [Fintype I] in
theorem minimax (hab : ∀ j, a j ≤ b j) (hl : IsLUB (Values lo hi y r d (-a)) L)
    (hu : IsLUB (Values lo hi y r d b) U) :
    Protects lo hi y r d a b (center L U) (radius L U) ∧
    ∀ c R, Protects lo hi y r d a b c R → radius L U ≤ R ∧
      (R = radius L U → c = center L U) := by
  constructor
  · rw [price_iff hab hl hu,sub_self,abs_zero,add_zero]
  intro c R hc
  rw [price_iff hab hl hu] at hc
  refine ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hc,fun he => ?_⟩
  rw [he,add_le_iff_nonpos_right] at hc
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hc (abs_nonneg _)))

omit [Fintype I] in
theorem sharp_error (hab : ∀ j, a j ≤ b j) (hl : IsLUB (Values lo hi y r d (-a)) L)
    (hu : IsLUB (Values lo hi y r d b) U) (ht : t < radius L U + |c-center L U|) :
    ∃ x u, Pattern d x ∧ Within lo hi y r x ∧ (∀ j, a j ≤ u j ∧ u j ≤ b j) ∧
      t < |pair u x-c| := by
  by_contra! hn
  have hh : Protects lo hi y r d a b c t := fun x hx he u hv => hn x u hx he hv
  exact not_le.mpr ht ((price_iff hab hl hu).mp hh)

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.lub_bound
#print axioms Kasumi.Impact.Cone.Price.price_iff
#print axioms Kasumi.Impact.Cone.Price.minimax
#print axioms Kasumi.Impact.Cone.Price.sharp_error
