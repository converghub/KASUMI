import FiniteWidthResponseExample

/-! Averaging the two boundary increments cancels the asymmetric quadratic term. The symmetric central interval removes it independently. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

def curve {K : Type} [_root_.Field K] (D t : K) := t^3-3*t^2/2+(3/4-D)*t
def descent {K : Type} [_root_.Field K] (D t : K) := t*(D-t^2/4)
def choiceD {K : Type} [_root_.Field K] (h A : K) := A/h+h^2/4

def cubicCurve (D : ℝ) : ℝ[X] :=
  X^3-C (3/2:ℝ)*X^2+C (3/4-D)*X

def shape (p : ℝ[X]) := -(3/4)-p.coeff 1-p.coeff 2

theorem cubic_monic (D : ℝ) : Lobe.admissible 2 (cubicCurve D) := by
  unfold Lobe.admissible cubicCurve
  constructor
  · apply (natDegree_add_le ..).trans
    apply max_le
    · exact (natDegree_sub_le ..).trans (max_le (natDegree_X_pow_le ..)
        ((natDegree_C_mul_le ..).trans ((natDegree_X_pow_le ..).trans (by decide))))
    exact (natDegree_C_mul_le ..).trans (natDegree_X.le.trans (by decide))
  norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X]

theorem eval_curve (D t : ℝ) : (cubicCurve D).eval t=curve D t := by
  simp only [cubicCurve,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,curve]
  ring

theorem decompose_cubic (hp : Lobe.admissible 2 p) (x : ℝ) :
    p.eval x = curve (shape p) x+(p.coeff 2+3/2)*(x^2-x)+p.coeff 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp.1)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hp.2,shape,curve]
  ring

theorem endpoint_pair (hp : Lobe.admissible 2 p) (s : ℝ) :
    p.eval s-p.eval 0+(p.eval 1-p.eval (1-s))=2*curve (shape p) s := by
  simp only [decompose_cubic hp,curve]
  ring

theorem center_pair (hp : Lobe.admissible 2 p) (s : ℝ) :
    p.eval ((1-s)/2)-p.eval ((1+s)/2)=descent (shape p) s := by
  simp only [decompose_cubic hp,curve,descent]
  ring

theorem curve_anti (he : D≤E) (hs : 0≤s) : curve E s≤curve D s := by
  unfold curve
  exact add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) hs) _

theorem curve_flip (D x : ℝ) : curve D (1-x)=curve D 1-curve D x := by
  unfold curve;ring

theorem descent_choice (hh : 0<h) (A : ℝ) : descent (choiceD h A) h=A := by
  rw [descent,choiceD,add_sub_cancel_right,mul_div_cancel₀ _ hh.ne']

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cubic_monic
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.eval_curve
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.decompose_cubic
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.endpoint_pair
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.center_pair
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.curve_anti
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.curve_flip
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.descent_choice
