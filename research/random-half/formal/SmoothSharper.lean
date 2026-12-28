import SmoothDiv

/-! Tighter constants for the dyadic estimate. A window of width 1
is charged at a smaller weight, justified by its exact query cost. -/
noncomputable section
namespace Kasumi.Smooth
open Finset
variable {I : Type}

/-- Query cost before accounting for aliasing or shared sites. -/
def cost (j : ℕ) : ℕ := (2*2^j-1)^2

theorem cost_bound (j : ℕ) : cost j ≤ 4 * 2^(2*j) := by
  unfold cost
  rw [pow_mul' 2 2 j,show (4:ℕ) * (2^j)^2 = (2*2^j)^2 by ring]
  exact Nat.pow_le_pow_left (Nat.sub_le _ _) _

theorem tent_support_cost [DecidableEq I] (P Q : Equiv.Perm I) (j : ℕ) (i : I) :
    ∃ S : Finset I, S.card ≤ cost j ∧
      ∀ f g, (∀ v ∈ S, f v = g v) → tent P Q (2^j) f i = tent P Q (2^j) g i :=
  tent_support_exact P Q (2^j) i

theorem cost_real (j : ℕ) :
    (cost j:ℝ) ≤ 4 * (taper j * (2:ℝ)^(2*j)) := by
  by_cases hj : j < 2
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> norm_num [cost,taper]
  have ht : taper j = 1 := by unfold taper; split_ifs <;> first | omega | rfl
  rw [ht,one_mul]
  exact_mod_cast cost_bound j

theorem block_one (P Q : Equiv.Perm I) (f : I → ℝ) : block P Q 1 f = f := by
  ext i
  simp [block,box]

theorem tent_one (P Q : Equiv.Perm I) (f : I → ℝ) : tent P Q 1 f = f := by
  ext i
  simp [tent,box]

variable [Fintype I]

theorem dyadic_paired (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (h v : I → ℝ) (d : ℕ) :
    (∑ j ∈ range d, taper j * (2:ℝ)^(2*j) *
      energy (tent P Q (2^j) (delta P h + delta Q v))) ≤
      (9/2) * ((energy h + energy v) -
        (energy (block P Q (2^d) h) + energy (block P Q (2^d) v))) := by
  induction d with
  | zero => simp [block_one]
  | succ d ih =>
    rw [sum_range_succ]
    linarith only [ih,smooth_div_curl P Q hPQ d h v]

theorem dyadic_seam_taper (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (h v z r : I → ℝ) (hr : ∀ i, r i = h i - h (P i) + (v i - v (Q i)) + z i)
    {m d : ℕ} (hd : 2^d ≤ m)
    (hz : ∀ s : ℕ, 0 < s → s ≤ m → (s:ℝ) * energy (box P s z) ≤ 2 * (m:ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1/a + 1/b ≤ 1) :
    (∑ j ∈ range d, taper j * (2:ℝ)^(2*j) *
      energy (tent P Q (2^j) r)) ≤
      a * (9/2) * (energy h + energy v) + b * ((2:ℝ)^d-1)*(2*(m:ℝ)) := by
  have hp := (dyadic_paired P Q hPQ h v d).trans
    (mul_le_mul_of_nonneg_left
      (sub_le_self _ (add_nonneg (energy_nonneg _) (energy_nonneg _))) (by norm_num))
  have hs := scales_seam P Q hPQ z hd hz
  rw [mul_assoc a,mul_assoc b]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hp ha.le)
    (mul_le_mul_of_nonneg_left hs hb.le))
  have he : r = delta P h + delta Q v + z := funext hr
  unfold scales
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [he,tent_add]
  let x := tent P Q (2^j) (delta P h + delta Q v)
  let y := tent P Q (2^j) z
  have ht := energy_pair ha hb hab x y
  let w : ℝ := taper j
  have hw : 0 ≤ w ∧ w ≤ 1 := taper_bounds j
  have hn : 0 ≤ (2:ℝ)^(2*j) := by positivity
  have hall := mul_le_mul_of_nonneg_left ht (mul_nonneg hw.1 hn)
  have hrest := mul_nonneg (sub_nonneg.mpr hw.2) (mul_nonneg hb.le
    (mul_nonneg hn (energy_nonneg y)))
  dsimp only [x,y,w] at hall hrest
  linarith only [hall,hrest]

theorem dyadic_seam_cost (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (h v z r : I → ℝ) (hr : ∀ i, r i = h i - h (P i) + (v i - v (Q i)) + z i)
    {m d : ℕ} (hd : 2^d ≤ m)
    (hz : ∀ s : ℕ, 0 < s → s ≤ m → (s:ℝ) * energy (box P s z) ≤ 2 * (m:ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1/a + 1/b ≤ 1) :
    (∑ j ∈ range d, (cost j:ℝ) * energy (tent P Q (2^j) r)) ≤
      4 * (a * (9/2) * (energy h + energy v) + b * ((2:ℝ)^d-1)*(2*(m:ℝ))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (dyadic_seam_taper P Q hPQ h v z r hr hd hz ha hb hab) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc 4]
  exact mul_le_mul_of_nonneg_right (cost_real j) (energy_nonneg _)

theorem dyadic_seam (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (h v z r : I → ℝ) (hr : ∀ i, r i = h i - h (P i) + (v i - v (Q i)) + z i)
    {m d : ℕ} (hd : 2^d ≤ m)
    (hz : ∀ s : ℕ, 0 < s → s ≤ m → (s:ℝ) * energy (box P s z) ≤ 2 * (m:ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1/a + 1/b ≤ 1) :
    (∑ j ∈ range d, (2:ℝ)^(2*j) * energy (tent P Q (2^j) r)) ≤
      a * (9/2) * (energy h + energy v) + b * ((2:ℝ)^d-1)*(2*(m:ℝ)) +
      (energy r / 2 + (7/4)*energy (tent P Q 2 r)) := by
  apply le_trans _ (add_le_add_right
    (dyadic_seam_taper P Q hPQ h v z r hr hd hz ha hb hab) _)
  have h0 := energy_nonneg r
  have h1 := energy_nonneg (tent P Q 2 r)
  cases d with
  | zero =>
    simp only [range_zero,sum_empty]
    linarith only [h0,h1]
  | succ d =>
    rw [sum_range_succ',sum_range_succ']
    cases d with
    | zero =>
      norm_num [taper,tent_one]
      linarith only [h1]
    | succ d =>
      rw [sum_range_succ',sum_range_succ']
      have ht (j : ℕ) : taper (j + 1 + 1) = 1 := by simp [taper]
      simp_rw [ht]
      norm_num only [taper,mul_zero,pow_zero,tent_one,one_mul,Nat.zero_add,Nat.add_zero,
        if_true,if_false,reduceCtorEq,mul_one,pow_one,show (1:ℕ) ≠ 0 by decide]
      ring_nf
      exact le_rfl

end Kasumi.Smooth
#print axioms Kasumi.Smooth.dyadic_paired
#print axioms Kasumi.Smooth.dyadic_seam_cost
#print axioms Kasumi.Smooth.dyadic_seam_taper
#print axioms Kasumi.Smooth.dyadic_seam
