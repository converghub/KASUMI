import CubicWindowReduction

/-! On a left window the minimum occurs at an endpoint. Reflection gives an endpoint maximum on a right window. No turning point is needed by the response. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

theorem slope (D x : ℝ) : (derivative (cubicCurve D)).eval x=3*(1/2-x)^2-D := by
  simp [cubicCurve,derivative_add,derivative_sub,derivative_mul,derivative_pow]
  ring

theorem no_valley (hd : 3/16≤D) (hu : u<v) (hv : v≤3/4)
    (h₁ : (derivative (cubicCurve D)).eval u<0)
    (h₂ : 0<(derivative (cubicCurve D)).eval v) : False := by
  rw [slope] at h₁ h₂
  have h : v<1/2 := by
    by_contra! h₀
    linarith only [hd,h₂,mul_nonneg (sub_nonneg.mpr hv) (show 0≤v-1/4 by linarith only [h₀])]
  have ht := mul_nonneg (sub_nonneg.mpr hu.le) (show 0≤1-v-u by linarith only [hu,h])
  linarith only [ht,h₁,h₂]

theorem left_minimum (hd : 3/16≤D) (ha : a≤x) (hb : x≤b) (hv : b≤3/4) :
    min (curve D a) (curve D b)≤curve D x := by
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  have h₃ := ha.lt_of_ne (fun he => h₁.ne (congrArg (curve D) he.symm))
  have h₄ := hb.lt_of_ne (fun he => h₂.ne (congrArg (curve D) he))
  rw [←eval_curve,←eval_curve] at h₁ h₂
  obtain ⟨u,hu,hu'⟩ := falling_somewhere h₃ h₁
  obtain ⟨v,hv',hv''⟩ := rising_somewhere h₄ h₂
  exact no_valley hd (hu.2.trans hv'.1) (hv'.2.le.trans hv) hu' hv''

theorem right_maximum (hd : 3/16≤D) (ha : a≤x) (hb : x≤b) (hv : 1/4≤a) :
    curve D x≤max (curve D a) (curve D b) := by
  have h := left_minimum hd (sub_le_sub_left hb 1) (sub_le_sub_left ha 1)
    (by linarith only [hv])
  rw [curve_flip,curve_flip,curve_flip] at h
  rcases min_le_iff.mp h with he|he
  · exact le_max_of_le_right (by linarith only [he])
  exact le_max_of_le_left (by linarith only [he])

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.slope
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.no_valley
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.left_minimum
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.right_maximum
