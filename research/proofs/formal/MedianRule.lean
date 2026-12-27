import MedianReflect
import MedianMiddle

/-! An exact rational rule for the third mean using the first two sums and a single noisy median. At and beyond radius one quarter the median itself can be discarded. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

def plateau {K : Type} [_root_.Field K] (a b : K) := 1/32+b/2-3*a/16

def recover {K : Type} [_root_.Field K] [LinearOrder K] (a b d v : K) :=
  if 1/4≤d then plateau a b
  else if gradient a b (v+d)≤0 then upperRule a b d v
  else if gradient a b (v-d)≤0 then lowerRule a b d v
  else offset a b+value a b (a/3)

theorem terminal_value (hx : x∈Icc (0:ℝ) 1) :
    0≤x^3-3*x^2/2+9*x/16 ∧ x^3-3*x^2/2+9*x/16≤1/16 := by
  constructor
  · linarith only [mul_nonneg hx.1 (sq_nonneg (x-3/4))]
  linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (x-1/4))]

theorem plateau_bound (hl : 0≤l) (h₁ : l≤t) (h₂ : t≤r) (hr : r≤1) :
    |(l^3+t^3+r^3)/3-plateau (l+t+r) (l^2+t^2+r^2)|≤1/32 := by
  have hx := terminal_value (x:=l) ⟨hl,h₁.trans (h₂.trans hr)⟩
  have hy := terminal_value (x:=t) ⟨hl.trans h₁,h₂.trans hr⟩
  have hz := terminal_value (x:=r) ⟨hl.trans (h₁.trans h₂),hr⟩
  rw [plateau,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

theorem ordered_safe (hl : 0≤l) (h₁ : l≤t) (h₂ : t≤r) (hr : r≤1) (ht : |t-v|≤d) :
    |(l^3+t^3+r^3)/3-recover (l+t+r) (l^2+t^2+r^2) d v|≤radius d := by
  rw [recover]
  split
  · rename_i he
    rw [cost_wide he]
    exact plateau_bound hl h₁ h₂ hr
  rename_i hu
  have hd := (abs_nonneg _).trans ht
  have he := (lt_of_not_ge hu).le
  split
  · exact upper_safe hl h₁ h₂ hr he ht (by assumption)
  rename_i hu
  split
  · exact lower_safe hl h₁ h₂ hr he ht (by assumption)
  rename_i hw
  have hc := central_bound hd he ht (central_slope h₁ h₂) (lt_of_not_ge hw) (lt_of_not_ge hu)
  rw [value_identity] at hc
  rw [mean_identity,add_sub_add_left_eq_sub]
  simpa using hc

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.terminal_value
#print axioms Kasumi.Buried.Moment.Higher.Median.plateau_bound
#print axioms Kasumi.Buried.Moment.Higher.Median.ordered_safe
