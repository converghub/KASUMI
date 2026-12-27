import MomentArea

/-! The normalized nonnegative density of an oriented pair of spectra and its distribution function. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral

def cdf (S T : Train a) (N : ℕ) (x : ℝ) := truncated S T N x / orientation S T N
def density (S T : Train a) (N : ℕ) (x : ℝ) :=
  N*truncated S T (N-1) x / orientation S T N

theorem cdf_cont (S T : Train a) (N : ℕ) : Continuous (cdf S T N) :=
  (rho_cont S T N).div_const _

theorem density_cont (S T : Train a) (N : ℕ) : Continuous (density S T N) :=
  (continuous_const.mul (rho_cont S T _)).div_const _

theorem cdf_deriv (S T : Train a) (x : ℝ) (hn : 2≤N) :
    HasDerivAt (cdf S T N) (density S T N x) x :=
  (rho_deriv S T x hn).div_const _

theorem cdf_integral (S T : Train a) (x : ℝ) (hn : 2≤N) :
    (∫ s in a.lo..x, density S T N s)=cdf S T N x := by
  rw [integral_eq_sub_of_hasDerivAt
    (fun t _ => cdf_deriv S T t hn) ((density_cont S T N).intervalIntegrable _ _)]
  simp only [cdf,trunc_zero _ _ le_rfl (by omega : 0<N),zero_div,sub_zero]

theorem outside (hn : 2≤N) (hp : Pair N S T) (hx : x≤a.lo ∨ a.hi≤x) :
    density S T N x=0 := by
  unfold density
  rcases hx with he|he
  · rw [trunc_zero _ _ he (by omega),mul_zero,zero_div]
  rw [truncated,at_upper _ he,at_upper _ he,shifted_match hp x _ (by omega),
    sub_self,mul_zero,zero_div]

theorem cdf_area (hn : 2≤N) (hp : Pair N S T) (hg : inverse T < inverse S) :
    (∫ s in a.lo..a.hi, cdf S T N s)=a.hi-mean S := by
  have he : 0<orientation S T N := (signed_equiv hn hp).1.mpr hg
  simp only [cdf,integral_div,total_area hn hp,mul_div_cancel_right₀ _ he.ne']

theorem probability (ha : a.lo<a.hi) (hn : 2≤N) (hp : Pair N S T)
    (hg : inverse T < inverse S) :
    (∀ s, 0≤density S T N s) ∧ (∫ s in a.lo..a.hi, density S T N s)=1 := by
  have he : 0<orientation S T N := (signed_equiv hn hp).1.mpr hg
  refine ⟨fun s => div_nonneg (mul_nonneg (by positivity)
    (density_nonneg ha hn hp hg.le s)) he.le,?_⟩
  rw [cdf_integral _ _ _ hn,cdf,trunc_full hp le_rfl,div_self he.ne']

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.cdf_cont
#print axioms Kasumi.Buried.Moment.density_cont
#print axioms Kasumi.Buried.Moment.cdf_deriv
#print axioms Kasumi.Buried.Moment.cdf_integral
#print axioms Kasumi.Buried.Moment.outside
#print axioms Kasumi.Buried.Moment.cdf_area
#print axioms Kasumi.Buried.Moment.probability
