import OpticKernel

/-! Log concavity in the sensor degree follows by transporting adjacent time slices on the reflected path. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

theorem start (N : ℕ) : Ordered N (U N 0) (U N 1) := by
  intro i j hi hj
  rcases hi.eq_or_lt with he|he
  · rw [he,neutral]
  have hz : U N 0 j=0 := by rw [U,silent (by omega) hj,Nat.cast_zero]
  rw [det,hz,mul_zero,sub_zero]
  exact mul_nonneg (nonneg _ _ _) (nonneg _ _ _)

theorem next (h : Ordered N (U N k) (U N (k+1))) :
    Ordered N (U N (k+1)) (U N (k+2)) := by
  intro i j hi hj
  rcases hi.eq_or_lt with he|he
  · rw [he,neutral]
  have hu : 0<j := by omega
  rw [det,lower_row k i N,upper_row hu hj (k+1),lower_row (k+1) i N,upper_row hu hj k]
  exact interior_pair h he hj (by unfold leftMass;split <;> norm_num)
    (by unfold leftMass;split <;> norm_num) (by unfold rightMass;split <;> norm_num)
    (by unfold rightMass;split <;> norm_num)

theorem ordered (N k : ℕ) : Ordered N (U N k) (U N (k+1)) := by
  induction k with
  | zero => exact start N
  | succ k ih => exact next ih

theorem successive (hn : 0<N) (k : ℕ) :
    U N (k+1) N^2-U N k N*U N (k+2) N=2*det (U N k) (U N (k+1)) (N-1) N := by
  rw [pow_two,last hn (k+1),det]
  nth_rw 1 [last hn k]
  ring

theorem log_concave (hn : 0<N) (k : ℕ) :
    coefficient N k*coefficient N (k+2)≤coefficient N (k+1)^2 := by
  have he := ordered N k (N-1) N (by omega) le_rfl
  have hh : U N k N*U N (k+2) N≤U N (k+1) N^2 := by
    rw [←sub_nonneg,successive hn]
    positivity
  simp only [antipode] at hh
  exact_mod_cast hh

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.start
#print axioms Kasumi.Buried.Moment.Higher.Optic.next
#print axioms Kasumi.Buried.Moment.Higher.Optic.ordered
#print axioms Kasumi.Buried.Moment.Higher.Optic.successive
#print axioms Kasumi.Buried.Moment.Higher.Optic.log_concave
