import ImpactOpenFold

/-! A quantitative order-two total positivity estimate. It is needed
for stable recovery from two pressures where each sensor alone may
allow two distinct gases. No lower bound on the base pressure enters. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

variable {a b h x y t : ℝ}

def contrastGain (a b h : ℝ) := (b-a)*(1-h)/8

theorem width_small (p : Range a b h) : h < 1 :=
  (lt_mul_of_one_lt_left p.width (p.first.trans p.order)).trans p.sound

theorem contrast_pos (p : Range a b h) : 0 < contrastGain a b h :=
  div_pos (mul_pos (sub_pos.mpr p.order) (sub_pos.mpr (width_small p))) (by norm_num)

theorem rate_floor (p : Range a b h) (ht : t ∈ Icc (-h) h) :
    contrastGain a b h ≤ (b-a)*(1+t)/(2*(1-a*t)*(1-b*t)) := by
  have hn : -t ∈ Icc (-h) h := ⟨neg_le_neg ht.2,neg_le.mp ht.1⟩
  obtain ⟨ha,hb,hr⟩ := domain p ht
  obtain ⟨ha',hb',_⟩ := domain p hn
  have h₁ : 1-a*t ≤ 2 := by linarith only [ha']
  have h₂ : 1-b*t ≤ 2 := by linarith only [hb']
  have e := sub_pos.mpr p.order
  apply div_le_div₀ (mul_pos e hr).le
    (mul_le_mul_of_nonneg_left (by linarith only [ht.1]) e.le) (mul_pos (mul_pos zero_lt_two ha) hb)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ zero_le_two) h₂ hb.le
    (by norm_num : (0:ℝ) ≤ 2*2)).trans_eq (by norm_num)

theorem contrast_bound (p : Range a b h) (hx : -h ≤ x) (hy : y ≤ h) (hxy : x ≤ y) :
    contrastGain a b h * (y-x) ≤ ratio a b h y - ratio a b h x := by
  have sub : Icc x y ⊆ Icc (-h) h := Icc_subset_Icc hx hy
  have k := weakInc hxy (f := fun z => ratio a b h z - contrastGain a b h * z)
    (f' := fun z => (b-a)*(1+z)/(2*(1-a*z)*(1-b*z)) - contrastGain a b h)
    (fun z hz => (ratio_deriv p (sub hz)).sub (hasDerivAt_id' z |>.const_mul (contrastGain a b h))
      |>.congr_deriv (by rw [mul_one]))
    (fun z hz => sub_nonneg.mpr (rate_floor p (sub (Ioo_subset_Icc_self hz))))
  dsimp only at k
  linarith only [k]

theorem right_floor (p : Range a b h) (ht : t ∈ Icc (-h) h) : 1/2 ≤ density b h t := by
  have hp := p.width
  obtain ⟨c,hc,ht'⟩ := exists_between ((lt_div_iff₀ hp).mpr p.sound)
  exact density_floor (b := c) ⟨p.first.trans p.order,hc,hp,(lt_div_iff₀ hp).mp ht'⟩ ht

theorem slope_minor (p : Range a b h) (hx : -h ≤ x) (hy : y ≤ h) (hxy : x ≤ y) :
    contrastGain a b h / 4 * (y-x) ≤
      density b h y * density a h x - density a h y * density b h x := by
  have k := contrast_bound p hx hy hxy
  have hk := mul_nonneg (contrast_pos p).le (sub_nonneg.mpr hxy)
  have hn := right_floor p ⟨hx,hxy.trans hy⟩
  have hl := density_floor p ⟨hx.trans hxy,hy⟩
  have hg : 1/4 ≤ density a h y * density b h x :=
    le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)*(1/2))
      (mul_le_mul hl hn (by norm_num) (Real.exp_pos _).le)
  have e := mul_le_mul k hg (by norm_num) (hk.trans k)
  have u := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (ratio a b h y - ratio a b h x))
    ((by norm_num : (0:ℝ) ≤ 1/4).trans hg)
  have q : Real.exp (ratio a b h y - ratio a b h x) * (density a h y * density b h x) =
      density b h y * density a h x := by
    unfold density ratio
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [q] at u
  linarith only [e,u]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.width_small
#print axioms Kasumi.Impact.Echo.contrast_pos
#print axioms Kasumi.Impact.Echo.rate_floor
#print axioms Kasumi.Impact.Echo.contrast_bound
#print axioms Kasumi.Impact.Echo.right_floor
#print axioms Kasumi.Impact.Echo.slope_minor
