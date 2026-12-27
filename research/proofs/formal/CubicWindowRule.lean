import CubicWindowSide

/-! A certified full oscillation bound gives a half-radius report from one appropriate endpoint. The endpoint choice depends only on the window midpoint and the two values. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

def oneSide {K : Type} [_root_.Field K] [LinearOrder K] (D A a b : K) :=
  if a+b≤1 then min (curve D a) (curve D b)+A/2
  else max (curve D a) (curve D b)-A/2

theorem left_return (hd : 3/16≤D) (ha : a≤x) (hb : x≤b) (hv : b≤3/4)
    (ha' : curve D x-curve D a≤A) (hb' : curve D x-curve D b≤A) :
    |curve D x-(min (curve D a) (curve D b)+A/2)|≤A/2 := by
  have hm := left_minimum hd ha hb hv
  rw [abs_le]
  refine ⟨by linarith only [hm],?_⟩
  rw [min_def]
  split <;> linarith only [ha',hb']

theorem right_return (hd : 3/16≤D) (ha : a≤x) (hb : x≤b) (hv : 1/4≤a)
    (ha' : curve D a-curve D x≤A) (hb' : curve D b-curve D x≤A) :
    |curve D x-(max (curve D a) (curve D b)-A/2)|≤A/2 := by
  have hm := right_maximum hd ha hb hv
  rw [abs_le]
  refine ⟨?_,by linarith only [hm]⟩
  rw [max_def]
  split <;> linarith only [ha',hb']

theorem one_side_error (hd : 3/16≤D) (h₀ : 0≤a) (ha : a≤x) (hb : x≤b) (h₁ : b≤1)
    (hh : b-a≤h) (hx : h≤1/2) (hc : Budget (cubicCurve D) 1 h A) :
    |curve D x-oneSide D A a b|≤A/2 := by
  have hu := hc a x h₀ ha (hb.trans h₁) (by linarith only [hb,hh])
  have hv := hc x b (h₀.trans ha) hb h₁ (by linarith only [ha,hh])
  rw [eval_curve,eval_curve,abs_le] at hu hv
  rw [oneSide]
  split
  · rename_i he
    exact left_return hd ha hb (by linarith only [hx,hh,he]) hu.2 (by linarith only [hv.1])
  rename_i he
  exact right_return hd ha hb (by linarith only [hx,hh,he]) (by linarith only [hu.1]) hv.2

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.left_return
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.right_return
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.one_side_error
