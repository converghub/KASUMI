import Smooth

/-! Adjustable energy weights and a source bound for a seam
intersecting a horizontal window at most once per row. -/
noncomputable section
namespace Kasumi.Smooth
open Finset
variable {I : Type} [Fintype I]

private theorem cross {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    2*x*y ≤ a*x^2 + 1/a*y^2 := by
  apply le_of_mul_le_mul_left _ ha
  have h : a * (1/a) = 1 := mul_div_cancel₀ _ ha.ne'
  nlinarith only [sq_nonneg (a*x-y),congrArg (fun c : ℝ => c*y^2) h]

theorem energy_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1/a + 1/b ≤ 1)
    (f g : I → ℝ) : energy (f + g) ≤ a * energy f + b * energy g := by
  unfold energy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  linarith only [cross ha (f i) (f i+g i),cross hb (g i) (f i+g i),
    mul_le_mul_of_nonneg_right hab (sq_nonneg (f i+g i))]

theorem energy_triple {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : 1/a + 1/b + 1/c ≤ 1) (f g h : I → ℝ) :
    energy (f + g + h) ≤ a * energy f + b * energy g + c * energy h := by
  unfold energy
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  linarith only [cross ha (f i) (f i+g i+h i),cross hb (g i) (f i+g i+h i),
    cross hc (h i) (f i+g i+h i),mul_le_mul_of_nonneg_right habc (sq_nonneg (f i+g i+h i))]

/-- An unnormalised energy sum. -/
def scales (P Q : Equiv.Perm I) (d : ℕ) (f : I → ℝ) : ℝ :=
  ∑ j ∈ range d, (2:ℝ)^(2*j) * energy (tent P Q (2^j) f)

theorem scales_delta (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (d : ℕ) (f : I → ℝ) : scales P Q d (delta P f) ≤ 4 * energy f := by
  have hs : scales P Q d (delta P f) ≤
      4 * (energy f - energy (box P (2^d) f)) := by
    induction d with
    | zero =>
      have h : box P 1 f = f := by ext i; simp [box]
      simp [scales,h]
    | succ d ih =>
      have hl := energy_delta P Q hPQ (show 0 < (2:ℕ)^d by positivity) f
      rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul'] at hl
      unfold scales at *
      rw [sum_range_succ,pow_succ' (2:ℕ) d]
      linarith only [ih,hl]
  linarith only [hs,energy_nonneg (box P (2^d) f)]

theorem scales_source (P Q : Equiv.Perm I) (d : ℕ) (f : I → ℝ) :
    scales P Q d f ≤ ((2:ℝ)^(2*d) - 1)/3 * energy f := by
  induction d with
  | zero => simp [scales]
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_left
      (energy_tent P Q (show 0 < (2:ℕ)^d by positivity) f)
      (show 0 ≤ (2:ℝ)^(2*d) by positivity)
    unfold scales at *
    rw [sum_range_succ,Nat.mul_succ,pow_add]
    linarith only [ih,h]

theorem scales_seam (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (z : I → ℝ) {m d : ℕ} (hd : 2^d ≤ m)
    (hz : ∀ s : ℕ, 0 < s → s ≤ m → (s:ℝ) * energy (box P s z) ≤ 2 * (m:ℝ)) :
    scales P Q d z ≤ ((2:ℝ)^d - 1) * (2*(m:ℝ)) := by
  induction d with
  | zero => simp [scales]
  | succ d ih =>
    rw [pow_succ] at hd
    have hle : 2^d ≤ m := by omega
    have hpos : 0 < (2:ℕ)^d := by positivity
    have hbox : energy (tent P Q (2^d) z) ≤ energy (box P (2^d) z) := by
      rw [tent_comm P Q hPQ]
      exact (energy_box Q hpos _).trans ((energy_box Q hpos _).trans (energy_box P hpos _))
    have h := (mul_le_mul_of_nonneg_left hbox
      (Nat.cast_nonneg (α := ℝ) (2^d : ℕ))).trans (hz _ hpos hle)
    rw [Nat.cast_pow,Nat.cast_ofNat] at h
    unfold scales at *
    rw [sum_range_succ,pow_succ (2:ℝ) d,pow_mul' (2:ℝ) 2 d]
    linarith only [ih hle,mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^d by positivity)]

theorem dyadic_weighted (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (h v z r : I → ℝ) (hr : ∀ i, r i = h i - h (P i) + (v i - v (Q i)) + z i)
    (d : ℕ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : 1/a + 1/b + 1/c ≤ 1) :
    (∑ j ∈ range d, (2:ℝ)^(2*j) * energy (tent P Q (2^j) r)) ≤
      a * (4 * energy h) + b * (4 * energy v) + c * (((2:ℝ)^(2*d) - 1)/3 * energy z) := by
  have hv : scales P Q d (delta Q v) = scales Q P d (delta Q v) := by
    unfold scales
    simp_rw [tent_comm P Q hPQ]
  have bounds := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (scales_delta P Q hPQ d h) ha.le)
    (mul_le_mul_of_nonneg_left (hv.le.trans (scales_delta Q P hPQ.symm d v)) hb.le))
    (mul_le_mul_of_nonneg_left (scales_source P Q d z) hc.le)
  apply le_trans _ bounds
  have he : r = delta P h + delta Q v + z := funext hr
  unfold scales
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [he,tent_add,tent_add]
  have htriple := energy_triple ha hb hc habc (tent P Q (2^j) (delta P h))
    (tent P Q (2^j) (delta Q v)) (tent P Q (2^j) z)
  linarith only [mul_le_mul_of_nonneg_left htriple (show 0 ≤ (2:ℝ)^(2*j) by positivity)]

end Kasumi.Smooth

#print axioms Kasumi.Smooth.dyadic_weighted
#print axioms Kasumi.Smooth.scales_seam
