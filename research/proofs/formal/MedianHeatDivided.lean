import MedianExample

/-! A finite-difference identity for reciprocal sums. Its kernel decreases in each of the four positive denominators. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def pole {K : Type} [_root_.Field K] (x : K) := 1/x

def fall {K : Type} [_root_.Field K] (x h : K) := pole x-pole (x+h)

def kernel {K : Type} [_root_.Field K] (x y h : K) :=
  (pole x+pole (y+h))*(pole y*pole (x+h))

theorem pole_pos (hx : 0<x) : 0<pole x := one_div_pos.mpr hx

theorem pole_strict (hx : 0<x) (hxy : x<y) : pole y<pole x :=
  one_div_lt_one_div_of_lt hx hxy

theorem pole_le (hx : 0<x) (hxy : x≤y) : pole y≤pole x :=
  one_div_le_one_div_of_le hx hxy

theorem kernel_pos (hx : 0<x) (hy : 0<y) (hh : 0≤h) : 0<kernel x y h :=
  mul_pos (add_pos (pole_pos hx) (pole_pos (by linarith only [hy,hh])))
    (mul_pos (pole_pos hy) (pole_pos (by linarith only [hx,hh])))

theorem kernel_le (hx : 0<x) (hy : 0<y) (hh : 0≤h)
    (hu : x≤u) (hv : y≤v) (hk : x+h≤u+k) (hs : y+h≤v+k) :
    kernel u v k≤kernel x y h := by
  have hp : 0<x+h := by linarith only [hx,hh]
  have hq : 0<y+h := by linarith only [hy,hh]
  exact mul_le_mul (add_le_add (pole_le hx hu) (pole_le hq hs))
    (mul_le_mul (pole_le hy hv) (pole_le hp hk)
      (pole_pos (hp.trans_le hk)).le (pole_pos hy).le)
    (mul_pos (pole_pos (hy.trans_le hv)) (pole_pos (hp.trans_le hk))).le
    (add_pos (pole_pos hx) (pole_pos hq)).le

theorem kernel_strict (hx : 0<x) (hu : x<u) (hh : 0≤h) :
    kernel u u h<kernel x x h := by
  have hp : 0<x+h := by linarith only [hx,hh]
  have hs := add_le_add_left hu.le h
  have hk : x+h≤u+h := by linarith only [hs]
  exact mul_lt_mul_of_pos_of_nonneg'
    (add_lt_add_of_lt_of_le (pole_strict hx hu) (pole_le hp hk))
    (mul_le_mul (pole_le hx hu.le) (pole_le hp hk)
      (pole_pos (hp.trans_le hk)).le (pole_pos hx).le)
    (mul_pos (pole_pos (hx.trans hu)) (pole_pos (hp.trans_le hk)))
    (add_pos (pole_pos hx) (pole_pos hp)).le

theorem kernel_identity (hx : 0<x) (hy : 0<y) (hh : 0≤h) :
    fall x h-fall y h=(y-x)*h*kernel x y h := by
  have hp : 0<x+h := by linarith only [hx,hh]
  have hq : 0<y+h := by linarith only [hy,hh]
  unfold kernel fall pole
  field_simp
  ring

theorem kernel_diag (hx : 0<x) (hh : 0≤h) :
    kernel x x h=(2*x+h)/(x*(x+h))^2 := by
  have hp : 0<x+h := by linarith only [hx,hh]
  unfold kernel pole
  field_simp
  ring

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.pole_pos
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.pole_strict
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.pole_le
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.kernel_pos
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.kernel_le
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.kernel_strict
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.kernel_identity
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.kernel_diag
