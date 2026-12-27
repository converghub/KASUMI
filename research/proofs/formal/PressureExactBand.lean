import PressureExactWindow

/-! A local supporting line certifies a global band because the window still contains the peak. Midpoint width is bounded by the endpoint slope bound times the dyadic radius. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork

structure Calibrated (F : ℝ → ℝ) (o : Reader) (M : ℝ) : Prop where
  value : ∀ t : ℚ, (t:ℝ) ∈ Domain → ((o t).value:ℝ)=F t
  line : ∀ t : ℚ, (t:ℝ) ∈ Domain → ∀ b ∈ Domain,
    F b ≤ F t + (b-t)*(o t).slope
  peak : ∀ t : ℚ, (t:ℝ) ∈ Domain → PeakAt F t → ∀ b ∈ Domain,
    (b-t)*(o t).slope ≤ 0
  limit : ∀ t : ℚ, (0:ℝ)<t → (t:ℝ)<1 → |((o t).slope:ℝ)| ≤ M

structure Certificate (F : ℝ → ℝ) (q : ℚ) (r : Report) : Prop where
  inside : (r.atParam:ℝ) ∈ Domain
  value : (lower r:ℝ)=F r.atParam
  cap : ∀ x ∈ Domain, F x ≤ upper r
  closed : complete q r=true

variable {F : ℝ → ℝ} {o : Reader} {M x : ℝ} {w : Window} {t d q : ℚ}

theorem gain_formula (w : Window) (t d : ℚ) :
    (gain w t d:ℝ)=max (((w.low:ℝ)-t)*d) (((w.high:ℝ)-t)*d) := by
  unfold gain
  push_cast
  rfl

theorem gain_ge (h : Contains x w) (t d : ℚ) :
    (x-t)*d ≤ (gain w t d:ℝ) := by
  rw [gain_formula]
  rcases le_total (d:ℝ) 0 with hd|hd
  · exact (mul_le_mul_of_nonpos_right (sub_le_sub_right h.left _) hd).trans (le_max_left ..)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right h.right _) hd).trans (le_max_right ..)

theorem gain_nonneg (w : Window) (ht : t ∈ Set.Icc w.low w.high) (d : ℚ) :
    0 ≤ gain w t d := by
  unfold gain
  rcases le_total d 0 with hd|hd
  · exact (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.1) hd).trans (le_max_left ..)
  exact (mul_nonneg (sub_nonneg.mpr ht.2) hd).trans (le_max_right ..)

theorem gain_center (h : Contains x w) (d : ℚ) :
    gain w (center w) d = (w.high-w.low)/2*|d| := by
  have hc : 0 ≤ (w.high-w.low)/2 := div_nonneg (sub_nonneg.mpr (window_order h).le) zero_le_two
  rw [gain,center,show w.low-(w.low+w.high)/2= -((w.high-w.low)/2) by ring,
    show w.high-(w.low+w.high)/2=(w.high-w.low)/2 by ring,neg_mul,max_comm]
  change |(w.high-w.low)/2*d|=_
  rw [abs_mul,abs_of_nonneg hc]

variable (hc : Calibrated F o M) (hx : x ∈ Domain) (hp : PeakAt F x) (h : Contains x w)

include hc hx hp h in
theorem sample_band (ht : t ∈ Set.Icc w.low w.high) :
    (lower (point o w t):ℝ) ≤ F x ∧ F x ≤ upper (point o w t) := by
  have ht' := admissible h ht
  change ((o t).value:ℝ) ≤ F x ∧ F x ≤ ((o t).value+gain w t (o t).slope:ℚ)
  rw [Rat.cast_add,hc.value t ht']
  exact ⟨hp _ ht',(hc.line t ht' x hx).trans
    (add_le_add_left (gain_ge h t _) _)⟩

include hc h in
theorem precision :
    (upper (point o w (center w)):ℝ)-lower (point o w (center w))
      ≤ M/(2:ℝ)^(w.depth+1) := by
  have hs := hc.limit (center w) (center_interior h).1 (center_interior h).2
  rw [upper,Rat.cast_add,add_sub_cancel_left]
  change (gain w (center w) (o (center w)).slope:ℝ) ≤ _
  rw [gain_center h,h.size]
  push_cast
  rw [←div_mul_eq_div_div,←pow_succ,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hs (by positivity)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.gain_formula
#print axioms Kasumi.PressureExact.gain_ge
#print axioms Kasumi.PressureExact.gain_nonneg
#print axioms Kasumi.PressureExact.gain_center
#print axioms Kasumi.PressureExact.sample_band
#print axioms Kasumi.PressureExact.precision
