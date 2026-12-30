import ImpactConePair

/-! A nonnegative variable is eliminated by single rows with nonnegative coefficient and pairs of opposite signs. The diagonal is available even for singleton index sets. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]


variable [DecidableEq I]

def unit (i k : I) : K := if k = i then 1 else 0

def cancel (a : I → K) (ik : I × I) (l : I) : K :=
  if 0 ≤ a ik.1 then unit ik.1 l
  else if 0 ≤ a ik.2 then a ik.2*unit ik.1 l+(-a ik.1)*unit ik.2 l else 0

variable (a b : I → K)

omit [Fintype I] in
theorem cancel_nonnegative (ik : I × I) (l : I) : 0 ≤ cancel a ik l := by
  have hu (j : I) : (0:K) ≤ unit j l := by unfold unit; split <;> simp
  unfold cancel
  split
  · exact hu _
  next h =>
    split
    · next k =>
        exact add_nonneg (mul_nonneg k (hu _)) (mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (hu _))
    exact le_rfl

omit [IsStrictOrderedRing K] in
theorem single {i : I} (hi : 0 ≤ a i) (k : I) : pair (cancel a (i,k)) b = b i := by
  simp [cancel,hi,pair,unit]

omit [IsStrictOrderedRing K] in
theorem opposite {i k : I} (hi : a i < 0) (hk : 0 ≤ a k) :
    pair (cancel a (i,k)) b = a k*b i-a i*b k := by
  simp [cancel,not_le.mpr hi,hk,pair,unit,add_mul,sum_add_distrib,sub_eq_add_neg]

omit [IsStrictOrderedRing K] in
theorem cancel_bound (ik : I × I) : 0 ≤ pair (cancel a ik) a := by
  obtain ⟨i,k⟩ := ik
  rcases le_or_gt 0 (a i) with hi|hi
  · rw [single _ _ hi]
    exact hi
  rcases le_or_gt 0 (a k) with hk|hk
  · rw [opposite _ _ hi hk,mul_comm,sub_self]
  simp [cancel,pair,not_le.mpr hi,not_le.mpr hk]

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.cancel_nonnegative
#print axioms Kasumi.Impact.Cone.single
#print axioms Kasumi.Impact.Cone.opposite
#print axioms Kasumi.Impact.Cone.cancel_bound
