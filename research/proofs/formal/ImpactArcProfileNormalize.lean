import ImpactArcProfileStrip

/-! Rescale z by R. The logarithm splits into a constant and a positive-series
remainder. The parameter sum lies strictly below one even on unbounded radii. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (R : ℝ)

def base := 1 + K p ^ 2 * (R+1/2)^2
def alpha := K p ^ 2 * R^2 / base p R
def beta := K p ^ 2 * R / base p R
def root (v : ℝ) := 1-Real.sqrt (1-v)
def loss (a b v : ℝ) := a*v + b*root v
def kernel (a b v : ℝ) := -Real.log (1-loss a b v)

theorem base_pos : 0 < base p R := den_pos p _

variable {R} (hR : 0 < R)
include hR

theorem simplex :
    0 < alpha p R ∧ 0 < beta p R ∧ alpha p R + beta p R < 1 := by
  have hk := K_pos p
  have hn := base_pos p R
  rw [alpha,beta]
  refine ⟨by positivity,by positivity,?_⟩
  rw [←add_div,div_lt_one hn,base]
  nlinarith only [sq_nonneg (K p)]

theorem height_unit {u : ℝ} (hu : |u| ≤ 1/2) :
    Cylinder.height R (u*R) = -1-R*Real.sqrt (1-u^2) := by
  have hh := sq_le_sq.mpr (show |u| ≤ |(1:ℝ)/2| from hu.trans (le_abs_self _))
  have hz : 4*(u*R)^2 - R^2 ≤ 0 := by
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg R)]
  rw [Cylinder.height,Cylinder.radicand,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hz (by positivity)),sub_zero,one_mul,
    show R^2-(u*R)^2 = R^2*(1-u^2) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hR.le]

theorem split_den {u : ℝ} (hu : |u| ≤ 1/2) :
    den p (Cylinder.height R (u*R)+1/2) =
      base p R*(1-loss (alpha p R) (beta p R) (u^2)) := by
  have h : 0 ≤ 1-u^2 := by
    have hh := sq_le_sq.mpr (show |u| ≤ |(1:ℝ)/2| from hu.trans (le_abs_self _))
    linarith
  have hb := base_pos p R
  rw [height_unit hR hu,den,loss,alpha,beta,root,mul_sub,mul_add,
    ←mul_assoc,←mul_assoc,mul_div_cancel₀ _ hb.ne',mul_div_cancel₀ _ hb.ne',base]
  nlinarith only [congrArg (fun y => K p^2*R^2*y) (Real.sq_sqrt h)]

theorem split_log {u : ℝ} (hu : |u| ≤ 1/2) :
    Real.log (den p (Cylinder.height R (u*R)+1/2)) =
      Real.log (base p R) - kernel (alpha p R) (beta p R) (u^2) := by
  have he := split_den p hR hu
  have hs : 0 < 1 - loss (alpha p R) (beta p R) (u^2) := by
    exact pos_of_mul_pos_right ((den_pos p _).trans_eq he) (base_pos p R).le
  rw [he,Real.log_mul (base_pos p R).ne' hs.ne',kernel,sub_neg_eq_add]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.base_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.simplex
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.height_unit
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.split_den
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.split_log
