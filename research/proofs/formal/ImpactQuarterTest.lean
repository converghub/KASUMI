import ImpactQuarterEdge
import ImpactShape

/-! Put s=(1+gh)/(1−gh/2), r=(g−1)/(2g). The sign of the
exponent derivative at z=h/2 reduces to the sign of this scalar. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

def test (r s : ℝ) := ((3-2*r)*s+2*r)*(s^r-1) - 3*r*(1-2*r)*(s*Real.log s) -
  2*r^2*(s^2+s-2)

def test₁ (r s : ℝ) := (3-2*r)*(s^r-1) + ((3-2*r)*s+2*r)*(r*s^(r-1)) -
  3*r*(1-2*r)*(Real.log s + 1) - 2*r^2*(2*s+1)

def test₂ (r s : ℝ) := (3-2*r)*(1+r)*r*s^(r-1) + 2*r*(r-1)*r*s^(r-2) -
  3*r*(1-2*r)/s - 4*r^2

def test₃ (r s : ℝ) := r/s^2 * (3*(1-2*r) -
  (3-2*r)*(1+r)*(1-r)*s^r + 2*r*(1-r)*(2-r)*s^(r-1))

variable (r : ℝ) {s : ℝ}

theorem test_first (hs : 0 < s) : HasDerivAt (test r) (test₁ r s) s := by
  have h := hasDerivAt_id' s
  have hl : HasDerivAt (fun x => x*Real.log x) (Real.log s+1) s := by
    apply (h.mul (Real.hasDerivAt_log hs.ne')).congr_deriv
    rw [mul_inv_cancel₀ hs.ne',one_mul]
  apply (((((h.const_mul (3-2*r)).add_const (2*r)).mul
    ((Shape.power_deriv r hs).sub_const 1)).sub (hl.const_mul (3*r*(1-2*r)))).sub
      ((((h.pow 2).add h).sub_const 2).const_mul (2*r^2))).congr_deriv
  unfold test₁
  ring

theorem test_second (hs : 0 < s) : HasDerivAt (test₁ r) (test₂ r s) s := by
  have h := hasDerivAt_id' s
  have hp := Shape.power_deriv r hs
  have hq := Shape.power_deriv (r-1) hs
  rw [show r-1-1 = r-2 by ring] at hq
  apply (((((hp.sub_const 1).const_mul (3-2*r)).add
    (((h.const_mul (3-2*r)).add_const (2*r)).mul (hq.const_mul r))).sub
      (((Real.hasDerivAt_log hs.ne').add_const 1).const_mul (3*r*(1-2*r)))).sub
        (((h.const_mul 2).add_const 1).const_mul (2*r^2))).congr_deriv
  rw [test₂,show s^(r-1) = s^(r-2)*s by
    rw [←Real.rpow_add_one hs.ne',show r-2+1 = r-1 by ring]]
  simp only [div_eq_mul_inv]
  ring

theorem test_third (hs : 0 < s) : HasDerivAt (test₂ r) (test₃ r s) s := by
  have h := hasDerivAt_id' s
  have hp := Shape.power_deriv (r-1) hs
  have hq := Shape.power_deriv (r-2) hs
  rw [show r-1-1 = r-2 by ring] at hp
  apply ((((hp.const_mul ((3-2*r)*(1+r)*r)).add (hq.const_mul (2*r*(r-1)*r))).sub
    ((hasDerivAt_const s (3*r*(1-2*r))).div h hs.ne')).sub_const (4*r^2)).congr_deriv
  rw [test₃,show s^r = s^(r-2)*s*s by
    rw [←Real.rpow_add_one hs.ne',←Real.rpow_add_one hs.ne',show r-2+1+1=r by ring],
    show s^(r-1) = s^(r-2)*s by
      rw [←Real.rpow_add_one hs.ne',show r-2+1=r-1 by ring],
    Real.rpow_sub_one hs.ne']
  field_simp
  ring

theorem third_neg (hr : r ∈ Ioo 0 (1/2:ℝ)) (hs : 1 ≤ s) : test₃ r s < 0 := by
  have hp := zero_lt_one.trans_le hs
  have hrp := hr.1
  have hx : 0 < 1-r := by linarith [hr.2]
  have hy : 0 < 2-r := by linarith
  have hz : 0 < 3-2*r := by linarith [hr.2]
  have hl := Real.one_le_rpow hs hr.1.le
  have hu := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith : r-1 ≤ 0)
  have e := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (3-2*r)*(1+r)*(1-r) by positivity)
  have f := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 2*r*(1-r)*(2-r) by positivity)
  apply mul_neg_of_pos_of_neg (by positivity : 0 < r/s^2)
  nlinarith only [e,f,sq_pos_of_pos hrp]

theorem test_pos (hr : r ∈ Ioo 0 (1/2:ℝ)) (hs : s ∈ Ioo 1 4) : 0 < test r s := by
  have hp (t : ℝ) (ht : t ∈ Icc (1:ℝ) 4) := zero_lt_one.trans_le ht.1
  refine hermite (fun t ht => test_first r (hp t ht)) (fun t ht => test_second r (hp t ht))
    (fun t ht => test_third r (hp t ht)) (fun _ ht => third_neg r hr ht.1.le)
    ?_ ?_ ?_ hs
  · simp only [test,Real.one_rpow,Real.log_one]; ring
  · simp only [test₁,Real.one_rpow,Real.log_one]; ring
  have h : test r 4 = 6*edge r := by unfold test edge; ring
  rw [h]
  exact (mul_pos (by norm_num) (edge_sign hr)).le

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.test_first
#print axioms Kasumi.Impact.Echo.test_second
#print axioms Kasumi.Impact.Echo.test_third
#print axioms Kasumi.Impact.Echo.third_neg
#print axioms Kasumi.Impact.Echo.test_pos
