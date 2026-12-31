import ImpactConePriceGuarantee

/-! Signed observations and a sharp reference-free radius on the rational coefficient box. An unbounded scalar has an improving direction by unbounded_iff. A finite radius has matching primal and dual witnesses on both sides. For fixed output coefficients take a = b and use scalar_iff. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → ℚ} {y r w : I → ℚ} {u d x z : J → ℚ} {t B : ℚ}

variable {a b : J → ℚ} {c R : K}


theorem rational_price (hle : ∀ j i, lo j i ≤ hi j i) (hd : ∀ j, 0 ≤ d j)
    (h : Outer lo hi y r d) (hab : ∀ j, a j ≤ b j) {v : I → ℚ}
    (hl : Match lo hi y r (-a) x v) (hu : Match lo hi y r b z w) :
    Protects (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) (liftV K d)
      (liftV K a) (liftV K b) c R ↔
      ↑(radius (cap y r v) (cap y r w)) + |c-↑(center (cap y r v) (cap y r w))| ≤ R := by
  have ha : ∀ j, liftV K a j ≤ liftV K b j := fun j => Rat.cast_le.mpr (hab j)
  have he := rational_match (K:=K) hle hd h hl
  rw [extended,←cast_negative] at he
  rw [price_iff ha he (rational_match hle hd h hu)]
  simp only [radius,center,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]

theorem rational_minimax (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) (hab : ∀ j, a j ≤ b j)
    (hh : Protects (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) (liftV K d)
      (liftV K a) (liftV K b) c R) :
    ∃ x z v w, Match lo hi y r (-a) x v ∧ Match lo hi y r b z w ∧
      let C := center (cap y r v) (cap y r w)
      let E := radius (cap y r v) (cap y r w)
      0 ≤ E ∧
      (∀ c' R' : K, Protects (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) (liftV K d)
        (liftV K a) (liftV K b) c' R' ↔ ↑E + |c'-↑C| ≤ R') ∧
      (∀ c' R' : ℚ, Protects lo hi y r d a b c' R' ↔ E + |c'-C| ≤ R') := by
  obtain ⟨hl,hu⟩ := (extended_limits hab).mp hh
  obtain ⟨x,v,hv⟩ := rational_finite hle hr hd h hl
  obtain ⟨z,w,hw⟩ := rational_finite hle hr hd h hu
  have hL := (match_iff hle hr hd h).mpr ⟨x,v,hv,rfl⟩
  have hU := (match_iff hle hr hd h).mpr ⟨z,w,hw,rfl⟩
  refine ⟨x,z,v,w,hv,hw,?_,fun _ _ => rational_price hle hd h hab hv hw,
    fun _ _ => price_iff hab hL hU⟩
  obtain ⟨s,hs,he⟩ := outer_iff.mp h
  exact (abs_nonneg _).trans ((minimax hab hL hU).1 s hs he a (fun j => ⟨le_rfl,hab j⟩))

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.rational_price
#print axioms Kasumi.Impact.Cone.Price.rational_minimax
