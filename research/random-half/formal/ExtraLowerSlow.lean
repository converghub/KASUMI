import LargeLowerMajorant

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Slow
open Large.Phase
variable {x u r : ℝ} {j : ℕ}


theorem series (hx : 0 ≤ x) (hu : x ≤ 1) :
    x+x^3/6 ≤ sinh x ∧ sinh x ≤ x+x^3/6+x^5/90 := by
  have h1 := abs_le.mp (exp_bound (by rwa [abs_of_nonneg hx] : |x|≤1) (by decide : 0<6))
  have h2 := abs_le.mp (exp_bound (by rwa [abs_neg,abs_of_nonneg hx] : |-x|≤1) (by decide : 0<6))
  rw [abs_of_nonneg hx] at h1
  rw [abs_neg,abs_of_nonneg hx] at h2
  norm_num [sum_range_succ,Nat.factorial] at h1 h2
  rw [sinh_eq]
  have ht := mul_le_mul_of_nonneg_right hu (pow_nonneg hx 5)
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,ht,pow_nonneg hx 5]

def diff (r x : ℝ) := 1-r^2 + (1-r^4)*x^2/3 + (1/20-r^6/36)*x^4 + x^6/270 + x^8/8100
def damped (x : ℝ) := 3/5*(1-7/32*(3/5*x)^2)

theorem diff_le (hx : 0 ≤ x) (hu : x ≤ u) (hr : 0 ≤ r) (ht : r ≤ 1) :
    diff r x ≤ diff r u := by
  have ha := pow_le_pow_left₀ hr ht 4
  have hb := pow_le_pow_left₀ hr ht 6
  have hc : 0 ≤ 1-r^4 := by norm_num at ha; linarith only [ha]
  have hd : 0 ≤ 1/20-r^6/36 := by norm_num at hb; linarith only [hb]
  unfold diff
  gcongr

theorem diff_bound (hx : 0 ≤ x) (hu : x ≤ 1) (hr : 0 ≤ r) (ht : r ≤ 1) :
    sinh x^2 - sinh (r*x)^2 ≤ x^2*diff r x := by
  have ha := series hx hu
  have hb := series (mul_nonneg hr hx) ((mul_le_of_le_one_left hx ht).trans hu)
  have h0 : 0 ≤ sinh x := le_trans (by positivity) ha.1
  unfold diff
  linarith only [pow_le_pow_left₀ h0 ha.2 2,pow_le_pow_left₀ (by positivity) hb.1 2]

theorem low (hx : 0 ≤ x) (hu : x ≤ u) (h1 : u ≤ 1) (hr : 0 ≤ r) (ht : r ≤ 1)
    (hc : diff r u ≤ damped u^2) :
    sinh x^2 - sin (3/5*x)^2 ≤ sinh (r*x)^2 := by
  have hs := (sin_local (by positivity : 0 ≤ 3/5*x) (by linarith only [hu,h1])).1
  have ht' : x*damped u ≤ sin (3/5*x) := by
    unfold damped
    linarith only [hs,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu 2) hx]
  have hd : 0 ≤ damped u := by
    unfold damped
    linarith only [pow_le_pow_left₀ (hx.trans hu) h1 2]
  have h2 := (diff_bound hx (hu.trans h1) hr ht).trans
    (mul_le_mul_of_nonneg_left ((diff_le hx hu hr ht).trans hc) (sq_nonneg _))
  linarith only [h2,pow_le_pow_left₀ (mul_nonneg hx hd) ht' 2]

end Slow

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Slow.low
