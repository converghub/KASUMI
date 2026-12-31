import ImpactConeSigned

/-! Transfer of rational witnesses and alternatives to any ordered field. Strict feasibility descends as well as ascends even on lower dimensional sets. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]

variable [Fintype J] {lo hi A : J → I → ℚ} {y r b v : I → ℚ} {x d : J → ℚ}


def liftV (K : Type) [Field K] (x : I → ℚ) : I → K := fun i => x i
def liftM (K : Type) [Field K] (A : J → I → ℚ) (j : J) := liftV K (A j)

include K in
theorem cast_pair : pair (liftV K v) (liftV K b) = ↑(pair v b) := by
  simp only [liftV,pair,Rat.cast_sum,Rat.cast_mul]

omit [Fintype I] in
theorem cast_act (i : I) :
    act univ (liftM K A) (liftV K x) i = ↑(act univ A x i) := by
  simp only [liftV,liftM,act,Rat.cast_sum,Rat.cast_mul]

omit [Fintype J] in
theorem cast_pattern : Pattern (liftV K d) (liftV K x) ↔ Pattern d x := by
  simp only [Pattern,liftV,Rat.cast_nonneg,Rat.cast_pos]

omit [Fintype I] in
theorem cast_within :
    Within (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) (liftV K x) ↔
    Within lo hi y r x := by
  simp only [Within,cast_act,liftV,←Rat.cast_add,←Rat.cast_sub,Rat.cast_le]

theorem cast_separator :
    Separator (liftM K A) (liftV K b) (liftV K d) (liftV K v) ↔ Separator A b d v := by
  simp only [Separator,liftM,cast_pair]
  simp only [liftV,←Rat.cast_mul,←Rat.cast_sum,Rat.cast_lt,Rat.cast_nonneg,Rat.cast_nonpos]

theorem cast_fits (hd : ∀ j, 0 ≤ d j) :
    Fits (liftM K A) (liftV K b) (liftV K d) ↔ Fits A b d := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨w,hw⟩ := (strict_iff hd).mp hs
    exact (strict_iff (fun j => Rat.cast_nonneg.mpr (hd j))).mpr
      ⟨_,cast_separator.mpr hw⟩ h
  rintro ⟨u,hu,ha⟩
  refine ⟨_,cast_pattern.mpr hu,fun i => ?_⟩
  rw [cast_act]
  exact Rat.cast_le.mpr (ha i)

theorem cast_outer (hd : ∀ j, 0 ≤ d j) :
    Outer (liftM K lo) (liftM K hi) (liftV K y) (liftV K r) (liftV K d) ↔
    Outer lo hi y r d := by
  have hs : stack (liftM K lo) (liftM K hi) = liftM K (stack lo hi) := by
    funext j k
    simp only [stack,liftM,liftV,apply_ite ((↑) : ℚ → K),Rat.cast_neg]
  have hb : rhs (liftV K y) (liftV K r) = liftV K (rhs y r) := by
    funext k
    simp only [rhs,liftV,apply_ite ((↑) : ℚ → K),Rat.cast_add,Rat.cast_sub]
  rw [Outer,hs,hb,cast_fits hd]
  rfl

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.cast_pair
#print axioms Kasumi.Impact.Cone.cast_act
#print axioms Kasumi.Impact.Cone.cast_pattern
#print axioms Kasumi.Impact.Cone.cast_within
#print axioms Kasumi.Impact.Cone.cast_separator
#print axioms Kasumi.Impact.Cone.cast_fits
#print axioms Kasumi.Impact.Cone.cast_outer
