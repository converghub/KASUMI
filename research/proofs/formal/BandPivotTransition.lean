import BandPivotMach

/-! The two crossing scales are positive. Between them the old
denominator is negative, with otherwise positive operators throughout. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable {k M : ℝ} (ha : 0<a) (hr : 0<r) (hk : 0<k)
variable (ht : transition r k<0)

def rootGap (r k : ℝ) := (centerCoeff r k)^2-12*lambda r k
def lower (r k : ℝ) := (centerCoeff r k-Real.sqrt (rootGap r k))/2
def upper (r k : ℝ) := (centerCoeff r k+Real.sqrt (rootGap r k))/2

include ht in
theorem center_pos : 0<centerCoeff r k := by
  rw [transition] at ht
  linarith only [Real.sqrt_nonneg (3*lambda r k),ht]

include hr hk ht in
theorem gap_pos : 0<rootGap r k := by
  have h := Real.sq_sqrt (mul_pos (by norm_num : (0:ℝ)<3) (lambda_pos hr hk)).le
  have hp := center_pos ht
  rw [transition] at ht
  rw [rootGap]
  have hs := mul_neg_of_neg_of_pos ht
    (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0:ℝ)≤2)
      (Real.sqrt_nonneg (3*lambda r k))) hp)
  nlinarith only [hs,h]

include hr hk ht in
theorem ordered : 0<lower r k ∧ lower r k<upper r k := by
  have h := gap_pos hr hk ht
  have hs := Real.sqrt_pos_of_pos h
  have he := Real.sq_sqrt h.le
  have hp := center_pos ht
  have hq := lambda_pos hr hk
  have hl : Real.sqrt (rootGap r k)<centerCoeff r k := by
    by_contra! hn
    have hx := mul_nonneg (sub_nonneg.mpr hn) (add_pos hs hp).le
    rw [rootGap] at he hx
    nlinarith only [hx,he,hq]
  rw [lower,upper]
  constructor <;> linarith only [hs,hl]

include hr hk ht in
theorem two_factors (a : ℝ) : quadratic r k a=(a-lower r k)*(a-upper r k) := by
  have he := Real.sq_sqrt (gap_pos hr hk ht).le
  rw [quadratic,lower,upper,rootGap]
  rw [rootGap] at he
  linear_combination he / 4

include ha hr hk ht in
theorem two_roots : denom a r (k*a)=0 ↔ a=lower r k ∨ a=upper r k := by
  rw [crossing ha hr hk,two_factors hr hk ht,mul_eq_zero,sub_eq_zero,sub_eq_zero]

include ha hr hk ht in
theorem negative_inside : denom a r (k*a)<0 ↔ lower r k<a ∧ a<upper r k := by
  have hp := prefactor_pos ha hr hk
  have h := (ordered hr hk ht).2
  rw [ray ha hr hk,two_factors hr hk ht]
  have hmul {x : ℝ} : prefactor r k a*x<0 ↔ x<0 :=
    ⟨fun hx => lt_of_not_ge fun hn => (not_le.mpr hx) (mul_nonneg hp.le hn),
      fun hx => mul_neg_of_pos_of_neg hp hx⟩
  rw [hmul,mul_neg_iff,sub_pos,sub_neg,sub_neg,sub_pos]
  exact or_iff_left (fun h' => (not_lt.mpr h.le) (h'.2.trans h'.1))

include ha hr hk ht in
theorem positive_outside :
    0<denom a r (k*a) ↔ a<lower r k ∨ upper r k<a := by
  rw [←not_le,le_iff_lt_or_eq,negative_inside ha hr hk ht,two_roots ha hr hk ht]
  have h := (ordered hr hk ht).2
  constructor
  · intro hn
    rcases lt_trichotomy a (lower r k) with hl|hl|hl
    · exact Or.inl hl
    · exact False.elim (hn (.inr (.inl hl)))
    rcases lt_trichotomy a (upper r k) with hh|hh|hh
    · exact False.elim (hn (.inl ⟨hl,hh⟩))
    · exact False.elim (hn (.inr (.inr hh)))
    exact Or.inr hh
  rintro (hl|hl) (⟨hx,hy⟩|hx|hx) <;> linarith

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.center_pos
#print axioms Kasumi.BandPivot.Layer.gap_pos
#print axioms Kasumi.BandPivot.Layer.ordered
#print axioms Kasumi.BandPivot.Layer.two_factors
#print axioms Kasumi.BandPivot.Layer.two_roots
#print axioms Kasumi.BandPivot.Layer.negative_inside
#print axioms Kasumi.BandPivot.Layer.positive_outside
