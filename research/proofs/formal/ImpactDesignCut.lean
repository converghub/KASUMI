import ImpactDesignWeights

/-! Elementary rational envelopes for the time quadrature. Repeated doubling bounds the exponential without a root or a floating point estimate. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Atlas.Cylinder (meshStep)
variable {T h b c z u v p r t : ℝ} {m n j k : ℕ} {x y : Heat}

theorem twice (hh : 0 < h) (hu : h ≤ 7/4) {j y : ℝ}
    (he : Real.exp (j*h) ≤ 1+y*h) :
    Real.exp ((j+j)*h) ≤ 1+(2*y+7/4*y^2)*h := by
  rw [add_mul,Real.exp_add,←sq]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le he 2).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg y) hh.le)]

theorem cut_small (hh : 0 < h) (hu : h ≤ 7/4) : 1/10 ≤ cut h := by
  have h₀ : Real.exp (1/4*h) ≤ 1+8/25*h := by
    rw [show 1/4*h=2*(h/8) by ring]
    apply (mul_le_mul_iff_of_pos_left (by linarith : 0 < 1-h/8)).mp
    linarith only [rational_exp (by positivity : 0 < h/8),
      mul_le_mul_of_nonneg_left hu hh.le]
  have he := twice hh hu (twice hh hu (twice hh hu h₀))
  norm_num at he
  rw [cut,le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))]
  linarith only [hh,he]

theorem cut_high (hh : 0 < h) : cut h ≤ 1/(1+h) := by
  rw [cut,div_le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
    (by positivity)]
  linarith only [quadratic_exp hh]

def sweeps (T : ℝ) := ⌈T⌉₊ * 5

theorem sweep_min (hT : 0 < T) : 2 ≤ sweeps T := by
  have hk := Nat.ceil_pos.mpr hT
  unfold sweeps
  omega

theorem retained (hT : 0 < T) : eps T (sweeps T) ≤ 1/32 := by
  have he := decay_sufficient hT (Nat.le_ceil T)
  rw [sweeps,eps,pow_mul]
  exact le_trans (pow_le_pow_left₀ (eps_bounds hT _).1.le he 5) (by norm_num)

theorem gap (T : ℝ) :
    net T 1 (sweeps T) + cut T = gain T 1 (sweeps T) := by
  rw [net_eq,sub_add_cancel]
  rfl

theorem separation (hT : 0 < T) {a d : ℝ} (ha : 0 < a) (ht : a ≤ T) (hd : 0 ≤ d)
    (hv : d ≤ 1-((1+a/32)/(1+a))^2) :
    d ≤ net T 1 (sweeps T)+cut T := by
  have hy : Relax.factor T (eps T (sweeps T)) ≤ (1+a/32)/(1+a) := by
    rw [Relax.factor,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [ht,mul_le_mul_of_nonneg_right (retained hT)
      (show 0 ≤ T*(1+a) by positivity)]
  have hy' := (Relax.factor_bound hT (eps_bounds hT (sweeps T)).1.le
    (eps_bounds hT _).2.1).1
  rw [gap,gain,ratio,pow_one,pow_one,le_div_iff₀ (sub_pos.mpr (pressure hT).2),Q]
  linarith only [mul_nonneg hd (pressure hT).1.le,hv,pow_le_pow_left₀ hy'.le hy 2]

theorem spread_any (hT : 0 < T) : 1/4 ≤ net T 1 (sweeps T) + cut T := by
  rcases le_total T 1 with hs|hs
  · linarith only [cut_floor hT hs,two_suffice hT Nat.one_pos (sweep_min hT)]
  exact separation hT one_pos hs (by norm_num) (by norm_num)

theorem spread_large (hT : 0 < T) (ht : 7/4 ≤ T) :
    17/20 ≤ net T 1 (sweeps T) + cut T :=
  separation hT (by norm_num) ht (by norm_num) (by norm_num)

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.twice
#print axioms Kasumi.Impact.Port.Design.cut_small
#print axioms Kasumi.Impact.Port.Design.cut_high
#print axioms Kasumi.Impact.Port.Design.sweep_min
#print axioms Kasumi.Impact.Port.Design.retained
#print axioms Kasumi.Impact.Port.Design.gap
#print axioms Kasumi.Impact.Port.Design.separation
#print axioms Kasumi.Impact.Port.Design.spread_any
#print axioms Kasumi.Impact.Port.Design.spread_large
