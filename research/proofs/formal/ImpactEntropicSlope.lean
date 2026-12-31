import ImpactEntropicShape

/-! The scaled difference D has a derivative whose sign is the sign
of a strictly decreasing function on the open admissible interval.
This uses no derivative with respect to an unknown material parameter. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Real Set Echo

variable {g h t x y : ℝ}

def Q (g x : ℝ) := J g x/x^2
def tilt (g h x : ℝ) := 2*(1-h*x)/((1+x)*(1+h*x)*(1+g*x))
def score (g h x : ℝ) := tilt g h x - Q g x
def D (g h x : ℝ) := J h x - (1-g*x)/(1-h*x)*J g x

theorem scaled_kernel (hg : 1 < g) (hx : 0 < x) (hy : x < y) (hs : g*y < 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    kernel g (x*t)*x/x^2 < kernel g (y*t)*y/y^2 := by
  have hp := zero_lt_one.trans hg
  have hz := hx.trans hy
  have hu := ht.1
  have hl := mul_lt_mul_of_pos_right hy hu
  have hr := mul_lt_of_lt_one_right hz ht.2
  have hj := (mul_lt_mul_of_pos_left hr hp).trans hs
  have hk := width_lt hg (mul_pos hz hu).le hj
  have ha := sub_pos.mpr (hl.trans hk)
  have hb := sub_pos.mpr hk
  have hc := sub_pos.mpr ((mul_lt_mul_of_pos_left hl hp).trans hj)
  have hd := sub_pos.mpr hj
  have hw : (1-y*t)*(1+y*t) < (1-x*t)*(1+x*t) := by
    linarith only [pow_lt_pow_left₀ hl (mul_pos hx hu).le (by decide : 2 ≠ 0)]
  have hw' : (1-g*(y*t))*(1+g*(y*t)) < (1-g*(x*t))*(1+g*(x*t)) := by
    linarith only [pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hl hp)
      (mul_pos hp (mul_pos hx hu)).le (by decide : 2 ≠ 0)]
  have form (z : ℝ) (hz' : 0 < z) : kernel g (z*t)*z/z^2 =
      2*(g+1)*t^2*z/((1-z*t)*(1+z*t)*((1-g*(z*t))*(1+g*(z*t)))) := by
    unfold kernel
    rw [←mul_assoc ((1-z*t)*(1+z*t)),div_mul_eq_mul_div,div_right_comm]
    congr 1
    field_simp
    ring
  rw [form x hx,form y hz]
  exact div_lt_div₀ (mul_lt_mul_of_pos_left hy (by positivity))
    ((mul_lt_mul_of_pos_right hw (by positivity : 0 < (1-g*(y*t))*(1+g*(y*t)))).trans
      (mul_lt_mul_of_pos_left hw' (by positivity))).le (by positivity) (by positivity)

theorem Q_strict (hg : 1 < g) (hx : 0 < x) (hy : x < y) (hs : g*y < 1) :
    Q g x < Q g y := by
  have hp := zero_lt_one.trans hg
  have hd (z : ℝ) (hz : 0 < z) (hz' : z ≤ y) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => J g (z*u)/z^2) (kernel g (z*t)*z/z^2) t := by
    have le := (mul_le_of_le_one_right hz.le ht.2).trans hz'
    have e := J_deriv hg (mul_nonneg hz.le ht.1)
      ((mul_le_mul_of_nonneg_left le hp.le).trans_lt hs)
    apply ((e.comp t ((hasDerivAt_id' t).const_mul z)).div_const (z^2)).congr_deriv
    ring
  have hi := inc zero_lt_one
    (fun t ht => (hd y (hx.trans hy) le_rfl t ht).sub (hd x hx hy.le t ht))
    (fun _ ht => sub_pos.mpr (scaled_kernel hg hx hy hs ht))
  rw [mul_zero,mul_zero,J_zero,zero_div,zero_div,sub_zero,mul_one,mul_one] at hi
  exact sub_pos.mp hi

theorem tilt_drop (p : Range g h y) (hx : 0 < x) (hy : x < y) :
    tilt g h y < tilt g h x := by
  have hp := zero_lt_one.trans p.first
  have hh := hp.trans p.order
  have ht := p.width
  have hq := mul_lt_mul_of_pos_left hy hh
  have hc := sub_pos.mpr (hq.trans p.sound)
  have hm : (1+x)*(1+h*x)*(1+g*x) ≤ (1+y)*(1+h*y)*(1+g*y) := by
    gcongr
  exact div_lt_div₀ (mul_lt_mul_of_pos_left (sub_lt_sub_left hq 1) zero_lt_two)
    hm (by positivity) (by positivity)

theorem score_drop (p : Range g h y) (hx : 0 < x) (hy : x < y) :
    score g h y < score g h x :=
  sub_lt_sub (tilt_drop p hx hy)
    (Q_strict p.first hx hy ((mul_lt_mul_of_pos_right p.order p.width).trans p.sound))

theorem D_formula (hs : h*x < 1) : D g h x = (F h x - F g x)/(1-h*x) := by
  rw [D,F,F,sub_div ((1-h*x)*J h x),mul_div_cancel_left₀ _ (sub_pos.mpr hs).ne',div_mul_eq_mul_div]

theorem D_zero (g h : ℝ) : D g h 0 = 0 := by simp [D,J_zero]

def rate (g h x : ℝ) := (h-g)/(1-h*x)^2 * (x^2*tilt g h x - J g x)

theorem D_deriv (hg : 1 < g) (hh : g < h) (hx : 0 ≤ x) (hs : h*x < 1) :
    HasDerivAt (D g h) (rate g h x) x := by
  have hu := (mul_le_mul_of_nonneg_right hh.le hx).trans_lt hs
  have ha := sub_pos.mpr hs
  have hb := sub_pos.mpr hu
  have hc := sub_pos.mpr (width_lt hg hx hu)
  have hp := zero_lt_one.trans hg
  have hq := hp.trans hh
  have ht : 0 < 1+x := by positivity
  have hj : 0 < 1+h*x := by positivity
  have hk : 0 < 1+g*x := by positivity
  have h₁ : HasDerivAt (fun t => (1-g*t)/(1-h*t)) ((h-g)/(1-h*x)^2) x := by
    apply ((((hasDerivAt_id' x).const_mul g).const_sub 1).div
      (((hasDerivAt_id' x).const_mul h).const_sub 1) ha.ne').congr_deriv
    ring
  have h₂ : kernel h x - (1-g*x)/(1-h*x)*kernel g x =
      (h-g)/(1-h*x)^2 * (x^2*tilt g h x) := by
    unfold kernel tilt
    field_simp
    ring
  apply ((J_deriv (hg.trans hh) hx hs).sub (h₁.mul (J_deriv hg hx hu))).congr_deriv
  rw [rate,mul_sub,←h₂]
  ring

theorem rate_sign (p : Range g h x) :
    (0 < rate g h x ↔ 0 < score g h x) ∧ (rate g h x < 0 ↔ score g h x < 0) := by
  have hv := sq_pos_of_pos p.width
  have hs := div_pos (sub_pos.mpr p.order) (sq_pos_of_pos (sub_pos.mpr p.sound))
  rw [rate,show x^2*tilt g h x - J g x = x^2*score g h x by
    rw [score,Q,mul_sub,mul_div_cancel₀ _ hv.ne'],mul_pos_iff_of_pos_left hs,
    mul_pos_iff_of_pos_left hv,←neg_pos,←mul_neg,←mul_neg,
    mul_pos_iff_of_pos_left hs,mul_pos_iff_of_pos_left hv,neg_pos]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.scaled_kernel
#print axioms Kasumi.Impact.Entropic.Q_strict
#print axioms Kasumi.Impact.Entropic.tilt_drop
#print axioms Kasumi.Impact.Entropic.score_drop
#print axioms Kasumi.Impact.Entropic.D_formula
#print axioms Kasumi.Impact.Entropic.D_zero
#print axioms Kasumi.Impact.Entropic.D_deriv
#print axioms Kasumi.Impact.Entropic.rate_sign
