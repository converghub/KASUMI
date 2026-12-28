import LargeLowerPhase

/-! Rational local estimates used to bound Fourier damping and the envelope between grid points. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

namespace Phase
open Real
variable {x : ℝ}

theorem sin_local (hx : 0 ≤ x) (h : x ≤ 1) :
    x*(1-7/32*x^2) ≤ sin x ∧ sin x ≤ x := by
  have ht := abs_le.mp (sin_bound (x:=x) (by rwa [abs_of_nonneg hx]))
  rw [abs_of_nonneg hx] at ht
  have hu := mul_le_mul_of_nonneg_right h (pow_nonneg hx 3)
  constructor <;> linarith only [ht.1,ht.2,hu,pow_nonneg hx 3]

theorem cos_local (hx : 0 ≤ x) (h : x ≤ 2) : 1-x^2/2 ≤ cos x := by
  have ht := sin_local (by positivity : 0 ≤ x/2) (by linarith only [h])
  have hu : 0 ≤ x/2*(1-7/32*(x/2)^2) := by
    have hh := pow_le_pow_left₀ hx h 2
    exact mul_nonneg (by positivity) (by linarith only [hh])
  have hh := pow_le_pow_left₀ (hu.trans ht.1) ht.2 2
  have hv := cos_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv
  linarith only [hv,hh,sin_sq_add_cos_sq (x/2)]

theorem sin_wide (hx : 0 ≤ x) (h : x ≤ 9/5) : 7/16*x ≤ sin x := by
  have ht := sin_local (by positivity : 0 ≤ x/2) (by linarith only [h])
  have h2 := pow_le_pow_left₀ hx h 2
  have hu : 4/5*(x/2) ≤ sin (x/2) := by
    refine le_trans ?_ ht.1
    linarith only [mul_le_mul_of_nonneg_right h2 hx,hx]
  have hc : 7/12 ≤ cos (x/2) := by
    refine le_trans ?_ (cos_local (by positivity) (by linarith only [h]))
    linarith only [h2]
  have he := mul_le_mul hu hc (by norm_num) (le_trans (by positivity) hu)
  have hv := sin_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv
  linarith only [hv,he,hx]

theorem sinh_local (hx : 0 ≤ x) (h : x ≤ 1) :
    x ≤ sinh x ∧ sinh x ≤ x*(1+x^2/6+x^3*(5/96)) := by
  have h1 := abs_le.mp (exp_bound (by rwa [abs_of_nonneg hx] : |x|≤1) (by decide : 0<4))
  have h2 := abs_le.mp (exp_bound (by rwa [abs_neg,abs_of_nonneg hx] : |-x|≤1) (by decide : 0<4))
  rw [abs_of_nonneg hx] at h1
  rw [abs_neg,abs_of_nonneg hx] at h2
  norm_num [sum_range_succ,Nat.factorial] at h1 h2
  rw [sinh_eq]
  have hu := mul_le_mul_of_nonneg_right h (pow_nonneg hx 3)
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hu,pow_nonneg hx 3]

theorem first_half (hx : 0 ≤ x) (h : x ≤ 1/2) :
    sinh x^2 - sin x^2 ≤ sinh (x/2)^2 := by
  have hs := sin_local hx (by linarith)
  have hh := sinh_local hx (by linarith)
  have h2 := pow_le_pow_left₀ hx h 2
  have h3 := pow_le_pow_left₀ hx h 3
  have ha : 47/50*x ≤ sin x := hs.1.trans' (by
    linarith only [mul_le_mul_of_nonneg_left h2 hx,hx])
  have hb : sinh x ≤ 21/20*x := hh.2.trans (by
    linarith only [mul_le_mul_of_nonneg_left h2 hx,mul_le_mul_of_nonneg_left h3 hx,hx])
  have he := (sinh_local (by positivity : 0 ≤ x/2) (by linarith)).1
  linarith only [pow_le_pow_left₀ (by positivity) ha 2,pow_le_pow_left₀ (hx.trans hh.1) hb 2,
    pow_le_pow_left₀ (by positivity) he 2,sq_nonneg x]

theorem first_mid (hx : 0 ≤ x) (h : x ≤ 3/4) :
    sinh x^2 - sin x^2 ≤ sinh (3*x/4)^2 := by
  have hs := sin_local hx (by linarith)
  have hh := sinh_local hx (by linarith)
  have h2 := pow_le_pow_left₀ hx h 2
  have h3 := pow_le_pow_left₀ hx h 3
  have ha : 7/8*x ≤ sin x := hs.1.trans' (by
    linarith only [mul_le_mul_of_nonneg_left h2 hx,hx])
  have hb : sinh x ≤ 9/8*x := hh.2.trans (by
    linarith only [mul_le_mul_of_nonneg_left h2 hx,mul_le_mul_of_nonneg_left h3 hx,hx])
  have he := (sinh_local (by positivity : 0 ≤ 3*x/4) (by linarith)).1
  linarith only [pow_le_pow_left₀ (by positivity) ha 2,pow_le_pow_left₀ (hx.trans hh.1) hb 2,
    pow_le_pow_left₀ (by positivity) he 2,sq_nonneg x]

theorem stronger {u : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) (hu : 2 ≤ u)
    (hu' : u=2 ∨ 3 ≤ u) (ht : u*x ≤ 9/5) :
    sinh x^2 - sin (u*x)^2 ≤ sinh 0^2 := by
  have hh := sinh_local hx (by linarith)
  have h2 := pow_le_pow_left₀ hx h 2
  have h3 := pow_le_pow_left₀ hx h 3
  have hb : sinh x ≤ 21/20*x := hh.2.trans (by
    linarith only [mul_le_mul_of_nonneg_left h2 hx,mul_le_mul_of_nonneg_left h3 hx,hx])
  have ha : sinh x ≤ sin (u*x) := by
    rcases hu' with rfl|hu'
    · refine hb.trans (le_trans ?_ (sin_local (by positivity : 0 ≤ 2*x) (by linarith)).1)
      linarith only [mul_le_mul_of_nonneg_left h2 hx,hx]
    refine hb.trans (le_trans ?_ (sin_wide (by positivity) ht))
    linarith only [mul_le_mul_of_nonneg_right hu' hx,hx]
  exact (sub_nonpos.mpr (pow_le_pow_left₀ (hx.trans hh.1) ha 2)).trans (sq_nonneg _)

end Phase

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Phase.stronger
#print axioms Kasumi.Grid.Large.Phase.first_half
#print axioms Kasumi.Grid.Large.Phase.first_mid
