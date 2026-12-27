import MomentKink

/-! A direct real proof of the known positivity of the truncated moment density, valid for repeated entries. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral

theorem moving (s x : ℝ) (hn : 2≤N) :
    HasDerivAt (fun t => hinge t N x) (N*hinge s (N-1) x) s := by
  have h := (hinge_smooth (-x) (-s) hn).comp s ((hasDerivAt_id' s).neg)
  have hh (m : ℕ) (t : ℝ) : hinge (-x) m (-t) = hinge t m x := by
    rw [hinge,hinge,show -x - -t = t-x by ring]
  simpa only [Function.comp_def,hh,mul_neg_one,neg_mul,neg_neg] using h

theorem sum_moving (xs : List ℝ) (s : ℝ) (hn : 2≤N) :
    HasDerivAt (fun t => testSum xs (hinge t N)) (N*testSum xs (hinge s (N-1))) s := by
  induction xs with
  | nil => simpa [testSum] using hasDerivAt_const s (0:ℝ)
  | cons x xs ih =>
    simpa only [testSum,List.map_cons,List.sum_cons,mul_add] using (moving s x hn).add ih

theorem rho_deriv (S T : Train a) (s : ℝ) (hn : 2≤N) :
    HasDerivAt (truncated S T N) (N*truncated S T (N-1) s) s := by
  unfold truncated
  rw [mul_sub]
  exact (sum_moving S.points s hn).sub (sum_moving T.points s hn)

theorem sum_cont (xs : List ℝ) (m : ℕ) : Continuous fun t => testSum xs (hinge t m) := by
  induction xs with
  | nil => exact continuous_const
  | cons p xs ih =>
    exact (((continuous_id.sub continuous_const).max continuous_const).pow m).add ih

theorem rho_cont (S T : Train a) (n : ℕ) : Continuous (truncated S T n) :=
  (sum_cont S.points n).sub (sum_cont T.points n)

theorem density_nonneg (ha : a.lo<a.hi) (hn : 2≤N) (hp : Pair N S T)
    (he : inverse T ≤ inverse S) (s : ℝ) : 0≤truncated S T (N-1) s := by
  have hv := (rho_deriv S T s hn).tendsto_slope_zero_right
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  apply nonneg_of_mul_nonneg_right _ hn'
  apply ge_of_tendsto hv
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  simp only [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht'.le)
    (sub_nonneg.mpr (trunc_mono ha hn hp he (le_add_of_nonneg_right ht'.le)))

theorem integrated (S T : Train a) (x y : ℝ) (hn : 2≤N) :
    (N:ℝ)*(∫ t in x..y, truncated S T (N-1) t)=truncated S T N y-truncated S T N x := by
  rw [←integral_const_mul]
  exact integral_eq_sub_of_hasDerivAt (fun t _ => rho_deriv S T t hn)
    ((continuous_const.mul (rho_cont S T _)).intervalIntegrable _ _)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.moving
#print axioms Kasumi.Buried.Moment.sum_moving
#print axioms Kasumi.Buried.Moment.rho_deriv
#print axioms Kasumi.Buried.Moment.sum_cont
#print axioms Kasumi.Buried.Moment.rho_cont
#print axioms Kasumi.Buried.Moment.density_nonneg
#print axioms Kasumi.Buried.Moment.integrated
