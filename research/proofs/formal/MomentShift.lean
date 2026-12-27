import MomentDensity

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def relocated (xs : List ℝ) (x : ℝ) := xs.map (fun p => p-x-3)

def mixedPower (xs : List ℝ) (x : ℝ) (m k : ℕ) :=
  testSum xs (fun p => p^k*(x-p)^m)

theorem same_polynomial (xs : List ℝ) (x : ℝ) (n : ℕ) :
    negatives (relocated xs x) n=mixedPower xs x n 0 := by
  unfold negatives relocated mixedPower testSum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_def,pow_zero,one_mul]
  rw [show -(p-x-3+3)=x-p by ring]

theorem mixed_zero (xs : List ℝ) (x : ℝ) (k : ℕ) :
    mixedPower xs x 0 k=powers xs k := by simp [mixedPower,powers]

theorem mixed_next (xs : List ℝ) (x : ℝ) (m k : ℕ) :
    mixedPower xs x (m+1) k=x*mixedPower xs x m k-mixedPower xs x m (k+1) := by
  unfold mixedPower
  rw [sub_eq_add_neg,←neg_one_mul,←test_scale,←test_scale,←test_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [pow_succ,pow_succ]
  ring

variable (hp : Pair N S T)
include hp

theorem equal_mixed (x : ℝ) (m k : ℕ) (h : m+k<N) :
    mixedPower S.points x m k=mixedPower T.points x m k := by
  induction m generalizing k with
  | zero => rw [mixed_zero,mixed_zero];exact hp.matches' k (by omega)
  | succ m ih => rw [mixed_next,mixed_next,ih k (by omega),ih (k+1) (by omega)]

theorem diff_mixed (x : ℝ) (m k : ℕ) (h : m+k=N) :
    mixedPower S.points x m k-mixedPower T.points x m k=(-1:ℝ)^m*lastGap N S T := by
  induction m generalizing k with
  | zero =>
    rw [mixed_zero,mixed_zero,pow_zero,one_mul,show k=N by omega,lastGap]
  | succ m ih =>
    rw [mixed_next,mixed_next,equal_mixed hp x m k (by omega),pow_succ]
    linarith only [ih (k+1) (by omega)]

theorem shifted_match (x : ℝ) (k : ℕ) (hk : k<N) :
    negatives (relocated S.points x) k=negatives (relocated T.points x) k := by
  rw [same_polynomial,same_polynomial,equal_mixed hp x k 0 (by omega)]

theorem shifted_sign (x : ℝ) :
    negatives (relocated S.points x) N-negatives (relocated T.points x) N =
      (-1:ℝ)^N*lastGap N S T := by
  rw [same_polynomial,same_polynomial,diff_mixed hp _ _ _ (by omega)]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.same_polynomial
#print axioms Kasumi.Buried.Moment.mixed_zero
#print axioms Kasumi.Buried.Moment.mixed_next
#print axioms Kasumi.Buried.Moment.equal_mixed
#print axioms Kasumi.Buried.Moment.diff_mixed
#print axioms Kasumi.Buried.Moment.shifted_match
#print axioms Kasumi.Buried.Moment.shifted_sign
