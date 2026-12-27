import BuriedSeparation

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {N : ℕ} {S T : Train a}

def product (S : Train a) := coeffs S.points S.points.length

theorem lower_shift {n : ℕ} (hm : Matches n S T) (j : ℕ) (hj : j ≤ n) :
    negatives S.points j = negatives T.points j := by
  rw [←shift_exact S.points j (S:=powers S.points) (fun _ _ => rfl),
    shift_exact T.points j (fun i hi => hm i (hi.trans hj))]

theorem lower_coeffs {n : ℕ} (hm : Matches n S T) (j : ℕ) (hj : j ≤ n) :
    coeffs S.points j = coeffs T.points j := by
  have he : ∀ i ≤ n, negatives S.points i = negatives S.points i := fun _ _ => rfl
  rw [←table_exact S.points n he j hj,table_exact T.points n (lower_shift hm) j hj]

theorem last_entry (hN : 0 < N) (hm : Matches (N-1) S T) :
    convolution (negatives S.points) (coeffs S.points) N -
    convolution (negatives T.points) (coeffs T.points) N =
      (-1:ℝ)^N*lastGap N S T := by
  rw [←negative_difference hN hm,convolution,convolution,←sum_sub_distrib,sum_eq_single 0]
  · simp [coefficient_zero]
  · intro j hj hn
    have h := mem_range.mp hj
    rw [lower_shift hm (N-j) (by omega),lower_coeffs hm j (by omega),sub_self]
  intro h
  exact (h (mem_range.mpr hN)).elim

theorem product_gap (hN : 0 < N) (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) :
    N*(product T-product S) = (-1:ℝ)^N*lastGap N S T := by
  have he := last_entry hN hm
  rw [newton,newton] at he
  rw [product,product,hs,ht]
  linear_combination he

theorem gap_abs (hN : 0 < N) (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) :
    |lastGap N S T| = N*|product T-product S| := by
  have he := congrArg abs (product_gap hN hs ht hm)
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg
    (show 0 ≤ (N:ℝ) by positivity)] at he
  exact he.symm

end Kasumi.Buried
#print axioms Kasumi.Buried.lower_shift
#print axioms Kasumi.Buried.lower_coeffs
#print axioms Kasumi.Buried.last_entry
#print axioms Kasumi.Buried.product_gap
#print axioms Kasumi.Buried.gap_abs
