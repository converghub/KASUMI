import ImpactConePriceMix

/-! Two signed prices cover a scalar with uncertain output coefficients. Necessity treats all coefficient intervals as a product. The implication from a certificate remains valid on any subfamily with shared coefficients. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → K} {y r w : I → K} {u d x z : J → K} {t B : K}

variable {a b : J → K} {c R L U : K}


def Protects (lo hi : J → I → K) (y r : I → K) (d a b : J → K) (c R : K) :=
  ∀ x, Pattern d x → Within lo hi y r x →
    ∀ u, (∀ j, a j ≤ u j ∧ u j ≤ b j) → |pair u x-c| ≤ R

omit [Fintype I] in
theorem measured_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i) :
    Protects lo hi y r d a b c R ↔
      ∀ x, Pattern d x → ∀ A, Between lo hi A → Observes A y r x →
        ∀ u, (∀ j, a j ≤ u j ∧ u j ≤ b j) → |pair u x-c| ≤ R := by
  constructor
  · exact fun h x hx _ ha he => h x hx ((sandwich ha hx).2 he)
  intro h x hx he
  obtain ⟨A,ha,hg⟩ := realize hle hr he
  exact h x hx A ha hg

omit [Fintype I] [IsStrictOrderedRing K] in
theorem scalar_iff : Protects lo hi y r d u u c R ↔
    ∀ x, Pattern d x → Within lo hi y r x → |pair u x-c| ≤ R := by
  constructor
  · exact fun h x hx he => h x hx he u (fun _ => ⟨le_rfl,le_rfl⟩)
  intro h x hx he v hv
  have e : v = u := funext fun j => le_antisymm (hv j).2 (hv j).1
  rw [e]
  exact h x hx he

omit [Fintype I] in
theorem limits_iff (hab : ∀ j, a j ≤ b j) :
    Protects lo hi y r d a b c R ↔
      (∀ x, Pattern d x → Within lo hi y r x → pair (-a) x ≤ R-c) ∧
      (∀ x, Pattern d x → Within lo hi y r x → pair b x ≤ R+c) := by
  constructor
  · intro h
    constructor
    · intro x hx he
      have hh := (abs_le.mp (h x hx he a (fun j => ⟨le_rfl,hab j⟩))).1
      rw [pair_negative]
      linarith only [hh]
    intro x hx he
    exact sub_le_iff_le_add.mp (abs_le.mp (h x hx he b (fun j => ⟨hab j,le_rfl⟩))).2
  rintro ⟨hl,hu⟩ x hx he v hv
  have hg (s t : J → K) (hst : ∀ j, s j ≤ t j) : pair s x ≤ pair t x :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hst j) (hx j).1
  apply abs_le.mpr
  refine ⟨?_,sub_le_iff_le_add.mpr ((hg v b (fun j => (hv j).2)).trans (hu x hx he))⟩
  have hh := hl x hx he
  rw [pair_negative] at hh
  linarith only [hh,hg a v (fun j => (hv j).1)]

theorem radius_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) (hab : ∀ j, a j ≤ b j) :
    Protects lo hi y r d a b c R ↔
      (∃ w, (∀ j, -a j ≤ cost lo hi w j) ∧ cap y r w ≤ R-c) ∧
      (∃ w, (∀ j, b j ≤ cost lo hi w j) ∧ cap y r w ≤ R+c) := by
  rw [limits_iff hab,upper_iff hle hr hd h,upper_iff hle hr hd h]
  rfl

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.measured_iff
#print axioms Kasumi.Impact.Cone.Price.scalar_iff
#print axioms Kasumi.Impact.Cone.Price.limits_iff
#print axioms Kasumi.Impact.Cone.Price.radius_iff
