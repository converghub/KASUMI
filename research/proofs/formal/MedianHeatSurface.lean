import MedianHeatExpansion

/-! The full-span gap is symmetric in two variables. Divided differences in the second variable give a decreasing score. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def left {K : Type} [_root_.Field K] (c q b : K) := c+(1-q)*b
def right {K : Type} [_root_.Field K] (c q b : K) := c+q*(1-b)
def secant {K : Type} [_root_.Field K] (c q b u : K) :=
  kernel (left c q b) (left c q u) q-kernel (right c q b) (right c q u) (1-q)
def score {K : Type} [_root_.Field K] (c q b : K) := secant c q b b

theorem left_pos (hc : 0<c) (hq : q≤1) (hb : 0≤b) : 0<left c q b :=
  add_pos_of_pos_of_nonneg hc (mul_nonneg (sub_nonneg.mpr hq) hb)

theorem right_pos (hc : 0<c) (hq : 0≤q) (hb : b≤1) : 0<right c q b :=
  add_pos_of_pos_of_nonneg hc (mul_nonneg hq (sub_nonneg.mpr hb))

theorem rearrange (c q b : ℝ) :
    span c q b=fall c 1-fall (left c q b) q-fall (right c q b) (1-q) := by
  unfold span gap fall left right
  rw [mul_comm (1-q) b,mul_comm q (1-b),show c+(1-b)*q+(1-q)+b*q=c+1 by ring]
  ring

theorem symmetry (c q b : ℝ) : span c q b=span c b q := by
  simp only [rearrange,fall,left,right]
  rw [show c+(1-q)*b=c+b*(1-q) by ring,
    show c+q*(1-b)=c+(1-b)*q by ring,
    show c+b*(1-q)+q=c+(1-b)*q+b by ring,
    show c+(1-b)*q+(1-q)=c+b*(1-q)+(1-b) by ring]
  ring

theorem quotient (hc : 0<c) (hq : q∈Icc (0:ℝ) 1)
    (hb : b∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    span c q u-span c q b=q*(1-q)*(u-b)*secant c q b u := by
  have ha := kernel_identity (left_pos hc hq.2 hb.1) (left_pos hc hq.2 hu.1) hq.1
  have he := kernel_identity (right_pos hc hq.1 hb.2) (right_pos hc hq.1 hu.2)
    (sub_nonneg.mpr hq.2)
  rw [show left c q u-left c q b=(1-q)*(u-b) by unfold left; ring] at ha
  rw [show right c q u-right c q b= -q*(u-b) by unfold right; ring] at he
  rw [rearrange,rearrange,secant]
  linarith only [ha,he]

theorem secant_le (hc : 0<c) (hq : q∈Icc (0:ℝ) 1)
    (hb : b∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (h₁ : b≤x) (h₂ : u≤y) :
    secant c q x y≤secant c q b u := by
  have ha : left c q b≤left c q x := add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hq.2))
  have he : left c q u≤left c q y := add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq.2))
  have hf : right c q x≤right c q b := add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ 1) hq.1)
  have hg : right c q y≤right c q u := add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ 1) hq.1)
  exact sub_le_sub
    (kernel_le (left_pos hc hq.2 hb.1) (left_pos hc hq.2 hu.1) hq.1 ha he
      (add_le_add ha le_rfl) (add_le_add he le_rfl))
    (kernel_le (right_pos hc hq.1 hx.2) (right_pos hc hq.1 hy.2)
      (sub_nonneg.mpr hq.2) hf hg (add_le_add hf le_rfl) (add_le_add hg le_rfl))

theorem score_strict (hc : 0<c) (hq : q∈Ico (0:ℝ) 1)
    (hb : b∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) (h : b<u) :
    score c q u<score c q b := by
  have hf : right c q u≤right c q b := add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h.le 1) hq.1)
  have ha : left c q b<left c q u := add_lt_add_left
    (mul_lt_mul_of_pos_left h (sub_pos.mpr hq.2)) c
  unfold score secant
  linarith only [kernel_strict (left_pos hc hq.2.le hb.1) ha hq.1,
    kernel_le (right_pos hc hq.1 hu.2) (right_pos hc hq.1 hu.2)
      (sub_nonneg.mpr hq.2.le) hf hf (add_le_add hf le_rfl) (add_le_add hf le_rfl)]

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.left_pos
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.right_pos
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.rearrange
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.symmetry
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.quotient
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.secant_le
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.score_strict
