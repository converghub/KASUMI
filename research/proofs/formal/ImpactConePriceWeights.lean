import ImpactConePriceEndpoint

/-! A signed observation weight uses the smaller of the two endpoint products. Opposing prices on a given sensor cannot improve this convention when radii and interval widths are nonnegative. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → K} {y r w : I → K} {u d x z : J → K} {t B : K}


variable {v : I × Bool → K}

omit [Fintype J] in
theorem expand_cost (hle : ∀ j i, lo j i ≤ hi j i) (w : I → K) (j : J) :
    pair (expand w) (stack lo hi j) = cost lo hi w j := by
  rw [pair,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  exact split_cost (a:=w i) (hle j i)

theorem expand_cap (w : I → K) :
    pair (expand w) (rhs y r) = cap y r w := by
  rw [pair,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  exact split_cap (w i) (y i) (r i)

omit [Fintype J] in
theorem compress_cost (hle : ∀ j i, lo j i ≤ hi j i) (hv : ∀ k, 0 ≤ v k) (j : J) :
    pair v (stack lo hi j) ≤ cost lo hi (compress v) j := by
  rw [pair,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool]
  exact two_cost (hv (i,true)) (hv (i,false)) (hle j i)

theorem compress_cap (hr : ∀ i, 0 ≤ r i) (hv : ∀ k, 0 ≤ v k) :
    cap y r (compress v) ≤ pair v (rhs y r) := by
  rw [pair,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool]
  exact two_cap (hv (i,true)) (hv (i,false)) (hr i)

omit [Fintype J] in
theorem expand_supports (hle : ∀ j i, lo j i ≤ hi j i)
    (hw : ∀ j, u j ≤ cost lo hi w j) : Supports (stack lo hi) u (expand w) := by
  refine ⟨expand_nonneg w,fun j => ?_⟩
  rw [expand_cost hle]
  exact hw j

omit [Fintype J] in
theorem compress_supports (hle : ∀ j i, lo j i ≤ hi j i) (hv : Supports (stack lo hi) u v) :
    ∀ j, u j ≤ cost lo hi (compress v) j :=
  fun j => (hv.2 j).trans (compress_cost hle hv.1 j)

theorem bound (hle : ∀ j i, lo j i ≤ hi j i)
    (hx : ∀ j, 0 ≤ x j) (he : Within lo hi y r x) (hw : ∀ j, u j ≤ cost lo hi w j) :
    pair u x ≤ cap y r w :=
  (weak hx (rows_iff.mpr he) (expand_supports hle hw)).trans_eq (expand_cap _)

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.expand_cost
#print axioms Kasumi.Impact.Cone.Price.expand_cap
#print axioms Kasumi.Impact.Cone.Price.compress_cost
#print axioms Kasumi.Impact.Cone.Price.compress_cap
#print axioms Kasumi.Impact.Cone.Price.expand_supports
#print axioms Kasumi.Impact.Cone.Price.compress_supports
#print axioms Kasumi.Impact.Cone.Price.bound
