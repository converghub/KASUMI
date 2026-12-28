import SmoothEnergy

/-! A single energy budget pays for the estimates on all dyadic scales.
The input can include a low-amplitude residual z on the whole torus. -/
noncomputable section
namespace Kasumi.Smooth
open Finset
variable {I : Type} [Fintype I]

/-- One differentiated direction, one undifferentiated direction. -/
theorem energy_delta (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    (s:ℝ)^2 * energy (tent P Q s (delta P f)) ≤
      4 * (energy (box P s f) - energy (box P (2*s) f)) := by
  rw [tent_comm P Q hPQ,← energy_drop P hs]
  exact mul_le_mul_of_nonneg_left
    ((energy_box Q hs _).trans (energy_box Q hs _)) (sq_nonneg _)

private theorem energy_add3 (a b c : I → ℝ) :
    energy (a + b + c) ≤ 3 * energy a + 3 * energy b + 3 * energy c := by
  unfold energy
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (a i-b i),sq_nonneg (a i-c i),sq_nonneg (b i-c i)]

private theorem level (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    {s : ℕ} (hs : 0 < s) (h v z r : I → ℝ)
    (hr : ∀ i, r i = h i - h (P i) + (v i - v (Q i)) + z i) :
    (s:ℝ)^2 * energy (tent P Q s r) ≤
      12 * (energy (box P s h) - energy (box P (2*s) h)) +
      12 * (energy (box Q s v) - energy (box Q (2*s) v)) +
      3 * (s:ℝ)^2 * energy z := by
  have he : r = delta P h + delta Q v + z := funext hr
  rw [he,tent_add,tent_add]
  have hh := energy_delta P Q hPQ hs h
  have hv := energy_delta Q P hPQ.symm hs v
  rw [tent_comm Q P hPQ.symm] at hv
  have hz := mul_le_mul_of_nonneg_left (energy_tent P Q hs z) (sq_nonneg (s:ℝ))
  have ht := mul_le_mul_of_nonneg_left
    (energy_add3 (tent P Q s (delta P h)) (tent P Q s (delta Q v)) (tent P Q s z))
    (sq_nonneg (s:ℝ))
  linarith only [ht,hh,hv,hz]

/-- Unspent energy at the last scale is retained. -/
theorem dyadic_remainder (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (h v z r : I → ℝ) (hr : ∀ i, r i = h i - h (P i) + (v i - v (Q i)) + z i) (d : ℕ) :
    (∑ j ∈ range d, (2:ℝ)^(2*j) * energy (tent P Q (2^j) r)) ≤
      12 * (energy h - energy (box P (2^d) h)) +
      12 * (energy v - energy (box Q (2^d) v)) + ((2:ℝ)^(2*d) - 1) * energy z := by
  induction d with
  | zero =>
    have first (X : Equiv.Perm I) (f : I → ℝ) : box X 1 f = f := by
      ext i
      simp [box]
    simp [first]
  | succ d ih =>
    have hl := level P Q hPQ (show 0 < (2:ℕ)^d by positivity) h v z r hr
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul'] at hl
    rw [sum_range_succ,pow_succ' (2:ℕ) d,Nat.mul_succ,pow_add]
    linarith only [hl,ih]

theorem dyadic (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (h v z r : I → ℝ) (hr : ∀ i, r i = h i - h (P i) + (v i - v (Q i)) + z i) (d : ℕ) :
    (∑ j ∈ range d, (2:ℝ)^(2*j) * energy (tent P Q (2^j) r)) ≤
      12 * energy h + 12 * energy v + (2:ℝ)^(2*d) * energy z := by
  have hbound := dyadic_remainder P Q hPQ h v z r hr d
  linarith only [hbound,energy_nonneg (box P (2^d) h),energy_nonneg (box Q (2^d) v),
    energy_nonneg z]

end Kasumi.Smooth

#print axioms Kasumi.Smooth.dyadic_remainder
#print axioms Kasumi.Smooth.dyadic
