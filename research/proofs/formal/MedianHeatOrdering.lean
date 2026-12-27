import MedianExample

/-! Three sorted numbers with the first two sums fixed. The extreme movements have the same direction and their sizes add up to the median movement. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
theorem balance (h₁ : x+t+z=y+u+w) (h₂ : x^2+t^2+z^2=y^2+u^2+w^2) :
    (y-x)*(t+u-x-y)=(w-z)*(z+w-t-u) := by
  linear_combination h₂-(t+u)*h₁

theorem outside (hx : x≤t) (hz : t≤z) (hy : y≤u) (hw : u≤w)
    (h₁ : x+t+z=y+u+w) (h₂ : x^2+t^2+z^2=y^2+u^2+w^2) (ht : u≤t) :
    x≤y ∧ z≤w := by
  have hb := balance h₁ h₂
  have hf : 0≤t+u-x-y := by linarith only [hx,hy]
  have hg : 0≤z+w-t-u := by linarith only [hz,hw]
  constructor
  · apply le_of_not_gt
    intro h₃
    have hp : 0<w-z := by linarith only [h₃,h₁,ht]
    have hh : 0<z+w-t-u := by linarith only [hz,hp,ht]
    exact not_le.mpr (mul_pos hp hh) (hb ▸ mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h₃.le) hf)
  apply le_of_not_gt
  intro h₃
  have hp : 0<y-x := by linarith only [h₃,h₁,ht]
  have hh : 0<t+u-x-y := by linarith only [hy,hp,ht]
  exact not_le.mpr (mul_pos hp hh) (hb.symm ▸ mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h₃.le) hg)

theorem movement (hx : x≤t) (hz : t≤z) (hy : y≤u) (hw : u≤w)
    (h₁ : x+t+z=y+u+w) (h₂ : x^2+t^2+z^2=y^2+u^2+w^2) :
    |x-y|+|z-w|=|t-u| := by
  rcases le_total u t with h|h
  · obtain ⟨hl,hr⟩ := outside hx hz hy hw h₁ h₂ h
    rw [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr hr),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h₁]
  obtain ⟨hl,hr⟩ := outside hy hw hx hz h₁.symm h₂.symm h
  rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr hr),
      abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [h₁]

theorem parameter (hx : x≤t) (hz : t≤z) (hy : y≤u) (hw : u≤w)
    (h₁ : x+t+z=y+u+w) (h₂ : x^2+t^2+z^2=y^2+u^2+w^2) (ht : u<t) :
    ∃ b s, 0≤b ∧ b≤1 ∧ t-u≤s ∧
      y=x+(1-b)*(t-u) ∧ w=x+(t-u)+s ∧ z=x+(1-b)*(t-u)+s ∧
      u=x+b*s ∧ t=x+(t-u)+b*s := by
  obtain ⟨hl,hr⟩ := outside hx hz hy hw h₁ h₂ ht.le
  let b := (w-z)/(t-u)
  let s := w-x-(t-u)
  have hq := sub_pos.mpr ht
  have hk : b*(t-u)=w-z := div_mul_cancel₀ _ hq.ne'
  have hu : b*s=u-x := by
    apply mul_right_cancel₀ hq.ne'
    rw [mul_right_comm,hk]
    dsimp only [s]
    linear_combination -h₂/2 + (y-x-w+z+t-u+2*x)*h₁/2
  have hs : t-u≤s := by unfold s; linarith only [hz,hy,h₁,hl,hr]
  refine ⟨b,s,div_nonneg (sub_nonneg.mpr hr) hq.le,
    (div_le_iff₀ hq).mpr (by linarith only [hl,h₁]),hs,?_⟩
  dsimp only [s] at hu ⊢
  repeat' apply And.intro
  all_goals linarith only [hk,hu,h₁]

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.balance
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.outside
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.movement
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.parameter
