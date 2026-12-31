import ImpactBracket

/-! Elementary finite inequalities over an ordered field. We keep the variable index first, so a nonnegative linear combination tests all inequalities at once. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K]
variable {I J L : Type} [Fintype I]


def pair (v x : I → K) := ∑ i, v i*x i

def act (s : Finset J) (A : J → I → K) (x : J → K) (i : I) := ∑ j ∈ s, x j*A j i

def combine [Fintype L] (R : L → I → K) (w : L → K) (i : I) := ∑ l, w l*R l i

theorem flip (s : Finset J) (A : J → I → K) (x : J → K) (v : I → K) :
    pair v (act s A x) = ∑ j ∈ s, x j * pair v (A j) := by
  simp only [pair,act,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => mul_left_comm _ _ _))

theorem combine_pair [Fintype L] (R : L → I → K) (w : L → K) (b : I → K) :
    pair (combine R w) b = ∑ l, w l * pair (R l) b := by
  simp only [combine,pair,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem pair_sub (v x y : I → K) :
    pair v (fun i => x i-y i) = pair v x-pair v y := by
  simp only [pair,mul_sub,sum_sub_distrib]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem pair_mono {v x y : I → K} (hv : ∀ i, 0 ≤ v i) (hx : ∀ i, x i ≤ y i) :
    pair v x ≤ pair v y := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hv i)

theorem pair_nonneg {v y : I → K} (hv : ∀ i, 0 ≤ v i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ pair v y := sum_nonneg fun i _ => mul_nonneg (hv i) (hy i)

theorem complement {s : Finset J} {A : J → I → K} {x : J → K} {v b : I → K}
    (hx : ∀ j, 0 ≤ x j) (he : ∀ i, act s A x i ≤ b i)
    (hv : ∀ i, 0 ≤ v i) (ha : ∀ j ∈ s, 0 ≤ pair v (A j)) :
    0 ≤ pair v b := by
  apply le_trans _ (pair_mono hv he)
  rw [flip]
  exact sum_nonneg fun j hj => mul_nonneg (hx j) (ha j hj)

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.flip
#print axioms Kasumi.Impact.Cone.combine_pair
#print axioms Kasumi.Impact.Cone.pair_sub
#print axioms Kasumi.Impact.Cone.pair_mono
#print axioms Kasumi.Impact.Cone.pair_nonneg
#print axioms Kasumi.Impact.Cone.complement
