import OpticStrict

/-! The scaled antipodal probability never decreases. This controls the pressure interval on which adjacent orders can switch. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

theorem downhill (hi : i<N) (k : ℕ) : U N k (i+1)≤U N k i := by
  induction k generalizing i with
  | zero =>
    rw [U,silent (by omega : 0< i+1) (by omega),Nat.cast_zero]
    exact nonneg _ _ _
  | succ k ih =>
    have hl : U N k i ≤ U N k (i-1) := by
      by_cases hx : i=0
      · simp [hx]
      simpa [Nat.sub_add_cancel (by omega : 1≤ i)] using ih (i:=i-1) (by omega)
    have hr : U N k (min (i+2) N)≤U N k (i+1) := by
      by_cases hx : i+1=N
      · rw [←hx,min_eq_right (by omega)]
      rw [min_eq_left (by omega)]
      exact ih (i:=i+1) (by omega)
    have hm := ih hi
    have hx := mul_le_mul_of_nonneg_left (hm.trans hl)
      (by unfold leftMass;split <;> norm_num : 0≤leftMass i)
    have hy := mul_le_mul_of_nonneg_left (hr.trans hm)
      (by unfold rightMass;split <;> norm_num : 0≤rightMass N (i+1))
    rw [upper_row (by omega : 0< i+1) hi k,lower_row,inner,inner,Nat.add_sub_cancel]
    linarith only [hx,hy]

theorem nondecreasing (hn : 0<N) (k : ℕ) : 4*coefficient N k≤coefficient N (k+1) := by
  have he := downhill (N:=N) (i:=N-1) (by omega) k
  rw [Nat.sub_add_cancel (by omega : 1≤N)] at he
  have hh : 4*U N k N≤U N (k+1) N := by rw [last hn];linarith only [he]
  rw [antipode,antipode] at hh
  exact_mod_cast hh

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.downhill
#print axioms Kasumi.Buried.Moment.Higher.Optic.nondecreasing
