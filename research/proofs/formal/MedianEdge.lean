import MedianCost

/-! A clipped endpoint bounds the unknown product. Multiplying by the available outer span reduces both clipping cases to one quadratic estimate. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

theorem endpoint_length (hl : l≤t) (hr : t≤r)
    (hg : gradient (l+t+r) (l^2+t^2+r^2) u≤0) : u≤r := by
  by_contra! h
  have hu := sub_pos.mpr (hr.trans_lt h)
  have hv := sub_pos.mpr (hl.trans_lt (hr.trans_lt h))
  have hw := sub_pos.mpr h
  rw [gradient_identity] at hg
  exact not_le_of_gt (add_pos (add_pos (mul_pos hv hu) (mul_pos hv hw)) (mul_pos hu hw)) hg

theorem clipped_product (ht : 0≤t) (hq : 0≤q) (hu : t+q≤r)
    (hw : w≤l*t*r) (hv : w≤q*(t+q-l)*(r-(t+q))) :
    w*(r-q)≤q*r*(t*(r-(t+q))) := by
  have hh : 0≤r-q := by linarith only [hu,ht]
  rcases le_total (l*(r-q)) (q*(r-(t+q))) with ha|ha
  · have hb := mul_le_mul_of_nonneg_right ha
      (mul_nonneg ht (show 0≤r by linarith only [hh,hq]))
    linarith only [hb,mul_le_mul_of_nonneg_right hw hh]
  have hb : (t+q-l)*(r-q)≤t*r := by linarith only [ha]
  have hc := mul_le_mul_of_nonneg_right hb (mul_nonneg hq (sub_nonneg.mpr hu))
  linarith only [hc,mul_le_mul_of_nonneg_right hv hh]

theorem product_gain (ht : 0≤t) (hq : 0≤q) (hu : t+q≤r) (hr : r≤1)
    (hw : w≤l*t*r) (hv : w≤q*(t+q-l)*(r-(t+q))) :
    w≤q*(1-q)/4 := by
  have hh : 0≤r-q := by linarith only [hu,ht]
  rcases hh.eq_or_lt with he|he
  · have hz : t=0 := by linarith only [ht,hu,he]
    rw [hz,mul_zero,zero_mul] at hw
    exact hw.trans (div_nonneg (mul_nonneg hq (by linarith only [he,hr])) (by norm_num))
  have h₁ := clipped_product ht hq hu hw hv
  have h₂ : t*(r-(t+q))≤(r-q)^2/4 := by linarith only [sq_nonneg (2*t-(r-q))]
  have h₃ : r*(r-q)≤1-q :=
    calc r*(r-q) ≤ 1*(r-q) := mul_le_mul_of_nonneg_right hr hh
         _ ≤ _ := by linarith only [hr]
  apply le_of_mul_le_mul_right _ he
  have h₄ : 0≤r := by linarith only [hh,hq]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hq h₄),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hq hh)]

def floorEnd {K : Type} [_root_.Field K] [LinearOrder K] (a b u : K) :=
  max 0 (value a b u)

theorem product_interval (h₀ : 0≤l) (hl : l≤t) (ht : t≤u) (hu : u≤r) (h₁ : r≤1) :
    let f := floorEnd (l+t+r) (l^2+t^2+r^2) u
    f≤l*t*r ∧ l*t*r-f≤(u-t)*(1-(u-t))/4 := by
  dsimp only [floorEnd]
  rw [value_identity]
  have hv : (u-l)*(u-t)*(u-r)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr (hl.trans ht))
      (sub_nonneg.mpr ht)) (sub_nonpos.mpr hu)
  have h₂ := h₀.trans hl
  refine ⟨max_le (mul_nonneg (mul_nonneg h₀ h₂) (h₂.trans (ht.trans hu)))
    (by linarith only [hv]),?_⟩
  exact product_gain h₂ (sub_nonneg.mpr ht) (by simpa using hu) h₁
    (l:=l) (sub_le_self _ (le_max_left ..)) (by
      linarith only [le_max_right 0 (l*t*r+(u-l)*(u-t)*(u-r))])

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.endpoint_length
#print axioms Kasumi.Buried.Moment.Higher.Median.clipped_product
#print axioms Kasumi.Buried.Moment.Higher.Median.product_gain
#print axioms Kasumi.Buried.Moment.Higher.Median.product_interval
