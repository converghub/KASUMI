import PressureWorkScaled

/-! The count-only storage bound includes the all-zero-storage case with denominator one. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (p a : Vec V) (L : ℝ)

def clipped (i : V) : ℝ := if productError g p a L i=0 then 0 else 1
def active := ∑ i, areaTerm g i 1
def cuts := ∑ i, clipped g p a L i
def denom := max 1 (active g)

omit [Fintype E] in
theorem count_pos : 0 < denom g := lt_of_lt_of_le one_pos (le_max_left ..)

omit [Fintype V] [Fintype E] in
theorem clip_nonneg (i : V) : 0 ≤ clipped g p a L i := by
  rw [clipped]; split_ifs <;> norm_num

omit [Fintype E] in
theorem bound_cuts (he : ∀ i, |productError g p a L i| ≤ 1) (i : V) :
    |productError g p a L i| ≤ if cuts g p a L=0 then 0 else 1 := by
  split_ifs with h
  · have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => clip_nonneg g p a L j)).mp h i
      (mem_univ i)
    simp [clipped] at hz
    simp [hz]
  exact he i

omit [Fintype V] [Fintype E] in
theorem clip_bound (b : ℝ) (he : ∀ i, |productError g p a L i| ≤ 1) (i : V) :
    (remainder g p a L b i)^2 ≤ areaTerm g i 1*b^2+clipped g p a L i*(1+2*|b|) := by
  let x := productError g p a L i
  have hx : |x| ≤ 1 := he i
  have hab : x^2 ≤ 1 := by nlinarith only [sq_abs x,pow_le_pow_left₀ (abs_nonneg x) hx 2]
  have hc : -x*b ≤ |b| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_neg]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans_eq (one_mul _)
  change (x-areaTerm g i b)^2 ≤ areaTerm g i 1*b^2+(if x=0 then 0 else 1)*(1+2*|b|)
  by_cases hh : x=0
  · rw [if_pos hh,hh]
    unfold areaTerm
    split_ifs <;> simp
  rw [if_neg hh]
  unfold areaTerm
  split_ifs
  · linarith only [hab,hc]
  linarith only [hab,abs_nonneg b]

omit [Fintype E] in
theorem sum_clip (b : ℝ) (he : ∀ i, |productError g p a L i| ≤ 1) :
    ∑ i, (remainder g p a L b i)^2 ≤ active g*b^2+cuts g p a L*(1+2*|b|) := by
  rw [active,cuts,sum_mul,sum_mul,←sum_add_distrib]
  exact sum_le_sum fun i _ => clip_bound g p a L b he i

omit [Fintype E] in
theorem summed (Q : ℝ) (he : ∀ i, |productError g p a L i| ≤ 1) :
    ∑ i, (remainder g p a L (Q/denom g) i)^2 ≤
      (Q^2+2*cuts g p a L*|Q|+cuts g p a L*denom g)/denom g := by
  have hk := count_pos g
  refine (sum_clip g p a L _ he).trans ?_
  have hℓ : active g ≤ denom g := le_max_right ..
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hℓ (sq_nonneg _)) _).trans ?_
  rw [abs_div,abs_of_pos hk]
  exact le_of_eq (by field_simp; ring)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.count_pos
#print axioms Kasumi.PressureWork.clip_nonneg
#print axioms Kasumi.PressureWork.bound_cuts
#print axioms Kasumi.PressureWork.clip_bound
#print axioms Kasumi.PressureWork.sum_clip
#print axioms Kasumi.PressureWork.summed
