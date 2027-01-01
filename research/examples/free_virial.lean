import EvolveMotion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A moving-pressure virial estimate. The integrating factors use the signed
dilation rate. Their primitives have no division by the initial velocity. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Set

def dilation (c t : ℝ) := 1+c*t

def rate (c t : ℝ) := c / dilation c t

def relative (c P : ℝ) (I M W : ℝ → ℝ) (t : ℝ) :=
  W t - rate c t * M t + (rate c t)^2 * I t - 2 * (P / dilation c t ^ 3)

structure Virial (c P T ε : ℝ) (I M W K E C D : ℝ → ℝ) : Prop where
  total : ∀ t ∈ Icc 0 T, W t = K t + E t + C t + D t
  kinetic : ∀ t ∈ Icc 0 T, 0 ≤ K t - rate c t * M t + (rate c t)^2 * I t
  elastic : ∀ t ∈ Icc 0 T, 0 ≤ E t
  volume : ∀ t ∈ Icc 0 T, 0 ≤ C t + D t - 2 * (P / dilation c t ^ 3)
  inertia : ∀ t ∈ Icc 0 T, HasDerivAt I (M t) t
  force : ∀ t ∈ Icc 0 T, HasDerivAt M (2*K t - 4*E t + 3*C t - 3*D t) t
  energy : ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt W v t ∧ v ≤ -6 * rate c t * D t + ε

variable {c P T ε t : ℝ} {I M W K E C D : ℝ → ℝ}

theorem dilation_rate (c t : ℝ) : HasDerivAt (dilation c) c t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul c).const_add 1)

theorem rate_deriv (h : 0 < dilation c t) :
    HasDerivAt (rate c) (-(rate c t)^2) t := by
  refine ((hasDerivAt_const t c).div (dilation_rate c t) h.ne').congr_deriv ?_
  simp only [rate,div_pow,zero_mul,zero_sub,neg_div]
  rw [sq c]

theorem potential_rate (h : 0 < dilation c t) (P : ℝ) :
    HasDerivAt (fun s => P / dilation c s ^ 3)
      (-3 * rate c t * (P / dilation c t ^ 3)) t := by
  refine ((hasDerivAt_const t P).div ((dilation_rate c t).pow 3) (pow_ne_zero _ h.ne')).congr_deriv ?_
  norm_num [rate]
  field_simp
  ring

namespace Virial

def coefficient (c : ℝ) : ℝ := if 0 ≤ c then 4 else -3

def weight (c t : ℝ) := if 0 ≤ c then 1 / (dilation c t)^4 else (dilation c t)^3

/-- The exact integral of the weight on [0,t], including c = 0. -/
def primitive (c t : ℝ) :=
  let a := dilation c t
  if 0 ≤ c then t * (1 + a + a^2) / (3 * a^3) else t * (1+a+a^2+a^3) / 4

theorem weight_positive (hp : 0 < dilation c t) : 0 < weight c t := by
  unfold weight
  split <;> positivity

theorem weight_rate (hp : 0 < dilation c t) :
    HasDerivAt (weight c) (-(coefficient c * rate c t) * weight c t) t := by
  unfold weight coefficient rate
  by_cases hc : 0 ≤ c
  · simp only [if_pos hc]
    refine ((hasDerivAt_const t (1:ℝ)).div ((dilation_rate c t).pow 4)
      (pow_ne_zero _ hp.ne')).congr_deriv ?_
    norm_num
    field_simp
    ring
  · simp only [if_neg hc]
    refine ((dilation_rate c t).pow 3).congr_deriv ?_
    norm_num
    field_simp
    ring

theorem primitive_rate (hp : 0 < dilation c t) :
    HasDerivAt (primitive c) (weight c t) t := by
  have h := dilation_rate c t
  have h₂ := (h.const_add 1).add (h.pow 2)
  unfold primitive weight
  by_cases hc : 0 ≤ c
  · simp only [if_pos hc]
    refine (((hasDerivAt_id' t).mul h₂).div ((h.pow 3).const_mul 3)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hp.ne'))).congr_deriv ?_
    norm_num
    field_simp
    unfold dilation
    ring
  · simp only [if_neg hc]
    refine (((hasDerivAt_id' t).mul (h₂.add (h.pow 3))).div_const 4).congr_deriv ?_
    norm_num [dilation]
    ring


theorem decompose (h : Virial c P T ε I M W K E C D) (ht : t ∈ Icc 0 T) :
    relative c P I M W t = (K t - rate c t * M t + (rate c t)^2 * I t) + E t +
      (C t + D t - 2 * (P / dilation c t ^ 3)) := by
  rw [relative,h.total t ht]
  ring

theorem nonnegative (h : Virial c P T ε I M W K E C D) (ht : t ∈ Icc 0 T) :
    0 ≤ relative c P I M W t := by
  rw [h.decompose ht]
  exact add_nonneg (add_nonneg (h.kinetic t ht) (h.elastic t ht)) (h.volume t ht)

/-- The kinetic, shear and volumetric portions contribute with signed
coefficients -2, 4 and -3 respectively. -/
theorem relative_rate (h : Virial c P T ε I M W K E C D) (hp : 0 < dilation c t)
    (ht : t ∈ Icc 0 T) :
    ∃ v, HasDerivAt (relative c P I M W) v t ∧
      v ≤ coefficient c * rate c t * relative c P I M W t + ε := by
  obtain ⟨u,hu,he⟩ := h.energy t ht
  have hr := rate_deriv hp
  have hd := ((hu.sub (hr.mul (h.force t ht))).add
    ((hr.pow 2).mul (h.inertia t ht))).sub ((potential_rate hp P).const_mul 2)
  refine ⟨_,hd,?_⟩
  rw [h.decompose ht]
  norm_num
  by_cases hc : 0 ≤ c
  · rw [coefficient,if_pos hc]
    have ho : 0 ≤ rate c t := div_nonneg hc hp.le
    linarith only [he,mul_nonneg ho (h.kinetic t ht),mul_nonneg ho (h.volume t ht)]
  · rw [coefficient,if_neg hc]
    have ho : rate c t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le hp.le
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg ho (h.kinetic t ht),
      mul_nonpos_of_nonpos_of_nonneg ho (h.elastic t ht)]

theorem decreasing (h : Virial c P T ε I M W K E C D)
    (hp : ∀ t ∈ Icc 0 T, 0 < dilation c t) :
    AntitoneOn (fun t => weight c t * relative c P I M W t - ε * primitive c t) (Icc 0 T) := by
  let g := fun t => weight c t * relative c P I M W t - ε * primitive c t
  have aux (s) (hs : s ∈ Icc 0 T) : ∃ v, HasDerivAt g v s ∧ v ≤ 0 := by
    obtain ⟨v,hv,he⟩ := h.relative_rate (hp s hs) hs
    refine ⟨_,((weight_rate (hp s hs)).mul hv).sub ((primitive_rate (hp s hs)).const_mul ε),?_⟩
    linarith only [mul_le_mul_of_nonneg_left he (weight_positive (hp s hs)).le]
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · obtain ⟨v,hv,_⟩ := aux s hs
    exact hv.continuousAt.continuousWithinAt
  · obtain ⟨v,hv,_⟩ := aux s (interior_subset hs)
    exact hv.differentiableAt.differentiableWithinAt
  · obtain ⟨v,hv,he⟩ := aux s (interior_subset hs)
    exact hv.deriv.le.trans he

/-- Initial discrepancy plus a uniform energy-rate defect, propagated
with a rational factor for expansion, compression or rest. -/
theorem bound (h : Virial c P T ε I M W K E C D)
    (hp : ∀ t ∈ Icc 0 T, 0 < dilation c t) (ht : t ∈ Icc 0 T) :
    relative c P I M W t ≤ (relative c P I M W 0 + ε * primitive c t) / weight c t := by
  apply (le_div_iff₀ (weight_positive (hp t ht))).mpr
  have hj := h.decreasing hp (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have h₀ : weight c 0 = 1 := by simp [weight,dilation]
  have h₁ : primitive c 0 = 0 := by simp [primitive]
  dsimp only at hj
  rw [h₀,h₁,one_mul,mul_zero,sub_zero] at hj
  rw [mul_comm]
  exact sub_le_iff_le_add.mp hj

theorem zero (h : Virial c P T 0 I M W K E C D)
    (hp : ∀ t ∈ Icc 0 T, 0 < dilation c t) (hi : relative c P I M W 0 = 0)
    {t} (ht : t ∈ Icc 0 T) : relative c P I M W t = 0 := by
  apply le_antisymm _ (h.nonnegative ht)
  simpa only [hi,zero_mul,zero_add,zero_div] using h.bound hp ht

end Virial
end Kasumi.FreeBoundary
end

#print axioms Kasumi.FreeBoundary.dilation_rate
#print axioms Kasumi.FreeBoundary.rate_deriv
#print axioms Kasumi.FreeBoundary.potential_rate
#print axioms Kasumi.FreeBoundary.Virial.weight_positive
#print axioms Kasumi.FreeBoundary.Virial.weight_rate
#print axioms Kasumi.FreeBoundary.Virial.primitive_rate
#print axioms Kasumi.FreeBoundary.Virial.decompose
#print axioms Kasumi.FreeBoundary.Virial.nonnegative
#print axioms Kasumi.FreeBoundary.Virial.relative_rate
#print axioms Kasumi.FreeBoundary.Virial.decreasing
#print axioms Kasumi.FreeBoundary.Virial.bound
#print axioms Kasumi.FreeBoundary.Virial.zero
