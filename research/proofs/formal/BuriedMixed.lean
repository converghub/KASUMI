import BuriedCos

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable (N : ℕ) (φ ψ C B : ℝ)
def mixed (m k : ℕ) := ∑ j ∈ range N,
  (C+B*cos (theta N φ j))^m * harmonic (theta N φ j) k

theorem raise_zero (m : ℕ) :
    mixed N φ C B (m+1) 0 = C*mixed N φ C B m 0 + B*mixed N φ C B m 1 := by
  unfold mixed
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [pow_succ,harmonic_zero,harmonic,Nat.cast_one,Nat.cast_zero,zero_mul,cos_zero]
  ring

theorem raise_succ (m k : ℕ) :
    mixed N φ C B (m+1) (k+1) = C*mixed N φ C B m (k+1) +
      B/2*(mixed N φ C B m (k+2)+mixed N φ C B m k) := by
  unfold mixed
  rw [mul_sum,←sum_add_distrib,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  linear_combination -B/2*(C+B*cos (theta N φ i))^m * adjacent (theta N φ i) k

theorem mixed_invariant (m k : ℕ) (hm : m+k < N) :
    mixed N φ C B m k = mixed N ψ C B m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [mixed,harmonic_zero]
    | succ k =>
      simp only [mixed,pow_zero,one_mul]
      rw [cancel N φ _ (by omega) (by omega),cancel N ψ _ (by omega) (by omega)]
  | succ m ih =>
    cases k with
    | zero => rw [raise_zero,raise_zero,ih 0 (by omega),ih 1 (by omega)]
    | succ k =>
      rw [raise_succ,raise_succ,ih (k+1) (by omega),ih (k+2) (by omega),ih k (by omega)]

def grid (N : ℕ) (φ C B : ℝ) :=
  List.ofFn fun j : Fin N => C+B*cos (theta N φ j.val)

theorem grid_sum (f : ℝ → ℝ) :
    testSum (grid N φ C B) f = ∑ j ∈ range N, f (C+B*cos (theta N φ j)) := by
  rw [testSum,grid,List.map_ofFn,List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j => f (C+B*cos (theta N φ j))) N

theorem grid_power (m : ℕ) (hm : m < N) :
    powers (grid N φ C B) m = powers (grid N ψ C B) m := by
  rw [powers,powers,grid_sum,grid_sum]
  simpa [mixed,harmonic_zero] using mixed_invariant N φ ψ C B m 0 (by omega)

end Kasumi.Buried
#print axioms Kasumi.Buried.raise_zero
#print axioms Kasumi.Buried.raise_succ
#print axioms Kasumi.Buried.mixed_invariant
#print axioms Kasumi.Buried.grid_sum
#print axioms Kasumi.Buried.grid_power
