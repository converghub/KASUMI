import CubicWindowCurve

/-! For a fixed step the largest increase can occur at the left edge, and the largest drop at the center. Three square identities supply the long-window bounds. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

theorem upper_arc (D : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤1) :
    curve D y-curve D x≤curve D (y-x) := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) hx) (sub_nonneg.mpr hy)
  unfold curve
  linarith only [h]

theorem lower_arc (D : ℝ) (hxy : x≤y) :
    -descent D (y-x)≤curve D y-curve D x := by
  have h := mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg (x+y-1))
  unfold curve descent
  linarith only [h]

theorem descent_increasing (hD : 3/16≤D) (hs : 0≤s) (hst : s≤t) (ht : t≤1/2) :
    descent D s≤descent D t := by
  have hv : D-(t^2+t*s+s^2)/4≥0 := by
    have ht' := hs.trans hst
    have ht'' := hst.trans ht
    have h₁ := mul_self_le_mul_self ht' ht
    have h₂ := mul_self_le_mul_self hs ht''
    have h₃ := mul_le_mul ht ht'' hs (by norm_num)
    linarith only [hD,h₁,h₂,h₃]
  rw [descent,descent]
  linarith only [mul_nonneg (sub_nonneg.mpr hst) hv]

theorem flat_top (u s : ℝ) :
    curve (3*(1/2-u)^2) u-curve (3*(1/2-u)^2) s=(u-s)^2*(3/2-2*u-s) := by
  unfold curve
  ring

theorem broad_top (hs : s≤1) : curve (3/16:ℝ) s≤1/16 := by
  unfold curve
  linarith only [mul_nonneg (sq_nonneg (1/4-s)) (sub_nonneg.mpr hs)]

theorem broad_drop (hs : 0≤s) : descent (3/16:ℝ) s≤1/16 := by
  unfold descent
  linarith only [mul_nonneg (sq_nonneg (1/2-s)) (add_nonneg zero_le_one hs)]

theorem broad_curve (hx : x∈Icc (0:ℝ) 1) :
    curve (3/16:ℝ) x∈Icc (0:ℝ) (1/16) := by
  refine ⟨?_,broad_top hx.2⟩
  unfold curve
  linarith only [mul_nonneg hx.1 (sq_nonneg (x-3/4))]

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.upper_arc
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.lower_arc
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.descent_increasing
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.flat_top
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.broad_top
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.broad_drop
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.broad_curve
