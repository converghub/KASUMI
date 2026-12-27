import WindowObservation
import RealCenterPremium

/-! Three simple branches, including their contacts. They are read off
from the first two moments, without solving a cubic. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Condition.RealCenter Fiber
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {A : Train pairRange} {w k : ℚ} {p q r x y z c u K : ℝ}

theorem factor_sum (h : x+y+z=0) (hs : x^2+y^2+z^2=6) :
    y*z=x^2-3 ∧ -2≤x ∧ x≤2 := by
  have hh : (y+z)^2=x^2 := by rw [show y+z= -x by linarith only [h],neg_sq]
  have hm : x^2≤4 := by nlinarith only [hh,hs,sq_nonneg (y-z)]
  exact ⟨by linarith only [hs,hh],by nlinarith only [hm],by nlinarith only [hm]⟩

theorem branch_bounds (h : x+y+z=0) (hs : x^2+y^2+z^2=6) (h₁ : x≤y) (h₂ : y≤z) :
    x∈Set.Icc (-2:ℝ) (-1) ∧ y∈Set.Icc (-1:ℝ) 1 ∧ z∈Set.Icc (1:ℝ) 2 ∧
      x*y*z=x^3-3*x ∧ x*y*z=z^3-3*z := by
  obtain ⟨hx,hx₁,_⟩ := factor_sum h hs
  have hy := (factor_sum (x:=y) (y:=x) (z:=z) (by linarith) (by linarith)).1
  obtain ⟨hz,_,hz₂⟩ := factor_sum (x:=z) (y:=x) (z:=y) (by linarith) (by linarith)
  have hx' : 1≤x^2 := by linarith only [hx,hy,hz,hs,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (h₁.trans h₂))]
  have hy' : y^2≤1 := by linarith only [hx,hy,hz,hs,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hz' : 1≤z^2 := by linarith only [hx,hy,hz,hs,mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr (h₁.trans h₂))]
  have h₀ : x≤0 ∧ 0≤z := by constructor <;> linarith only [h,h₁,h₂]
  refine ⟨⟨hx₁,?_⟩,⟨?_,?_⟩,⟨?_,hz₂⟩,?_,?_⟩
  · by_contra! hh; nlinarith only [hx',mul_pos (show 0<x+1 by linarith) (show 0<1-x by linarith [h₀.1])]
  · nlinarith only [hy']
  · nlinarith only [hy']
  · by_contra! hh; nlinarith only [hz',mul_pos (show 0<z+1 by linarith [h₀.2]) (sub_pos.mpr hh)]
  · rw [mul_assoc,hx];ring
  rw [hz];ring

end Kasumi.Window
#print axioms Kasumi.Window.factor_sum
#print axioms Kasumi.Window.branch_bounds
