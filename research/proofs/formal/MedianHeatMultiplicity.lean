import MedianExample

/-! A quartic with negative leading term and positive endpoints. Any stationary zero strictly between them has a positive quadratic coefficient after centering. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def quartic {K : Type} [_root_.Field K] (a b c d e x : K) :=
  a*x^4+b*x^3+c*x^2+d*x+e
def slope4 {K : Type} [_root_.Field K] (a b c d x : K) :=
  4*a*x^3+3*b*x^2+2*c*x+d
def shifted2 {K : Type} [_root_.Field K] (a b c x : K) := 6*a*x^2+3*b*x+c
def shifted3 {K : Type} [_root_.Field K] (a b x : K) := 4*a*x+b

theorem decompose (h₁ : quartic a b c d e r=0) (h₂ : slope4 a b c d r=0) (x : ℝ) :
    quartic a b c d e x=(x-r)^2*(shifted2 a b c r+shifted3 a b r*(x-r)+a*(x-r)^2) := by
  unfold quartic at h₁ ⊢
  unfold slope4 at h₂
  unfold shifted2 shifted3
  linear_combination h₁+(x-r)*h₂

theorem centered_pos (ha : a<0) (h₀ : 0<quartic a b c d e 0)
    (h₃ : 0<quartic a b c d e 1) (hr : r∈Ioo (0:ℝ) 1)
    (h₁ : quartic a b c d e r=0) (h₂ : slope4 a b c d r=0) :
    0<shifted2 a b c r := by
  rw [decompose h₁ h₂] at h₀ h₃
  have hl := pos_of_mul_pos_right h₀ (sq_nonneg _)
  have hh := pos_of_mul_pos_right h₃ (sq_nonneg _)
  have hp := sub_pos.mpr hr.2
  have hn := mul_neg_of_neg_of_pos ha (mul_pos hr.1 hp)
  linarith only [mul_pos hp hl,mul_pos hr.1 hh,hn]

theorem bottom_pair (h₁ : quartic a b c d e r=0) (h₂ : slope4 a b c d r=0) :
    d= -4*a*r^3-3*b*r^2-2*c*r ∧ e=3*a*r^4+2*b*r^3+c*r^2 := by
  unfold quartic at h₁
  unfold slope4 at h₂
  exact ⟨by linarith only [h₂],by linear_combination h₁-r*h₂⟩

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.decompose
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.centered_pos
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.bottom_pair
