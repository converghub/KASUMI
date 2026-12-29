import ImpactBlockingExpected

/-! A concrete tail guarantee for the rejection loop. After three times
the sum of the accepted-round budget and b extra rounds, the probability
of still lacking a certificate is at most 2 to the power -b. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

variable [Fintype ι] [Nonempty ι] [NeZero m] {p : ι → ℕ} {g : Fin 4 → ι} {k : ℕ}

theorem contraction (hm : 63 ≤ m) (hp : ∀ i, 0 < p i) {G : (ι → ℕ) → ℝ}
    {C : ℝ} (hc : 0 ≤ C) (hr : G p ≤ 2*C)
    (ha : ∀ f : Fin m → ι, Accept d p f → (¬ ∀ i, ¬ changes d f i) →
      G (boost d p f) ≤ C) :
    (∑ f : Fin m → ι, chance p f * after d p f G) ≤ 3/2*C := by
  have h1 (f : Fin m → ι) :
      (if Accept d p f then chance p f else 0) * C + chance p f * after d p f G ≤
        chance p f * (2*C) := by
    have hf := chance_nonneg p f
    by_cases he : Accept d p f
    · rw [if_pos he,after,if_pos he,← mul_add]
      apply mul_le_mul_of_nonneg_left _ hf
      split
      · linarith
      rename_i hn
      linarith only [ha f he hn]
    rw [if_neg he,after,if_neg he,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_left hr hf
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun f _ => h1 f)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,probabilities (positive hp),
    one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right (probability_half d (positive hp) hm) hc
  linarith only [h2,h3]

theorem geometric (hm : 63 ≤ m) (hg : score d g = score d id)
    (hp : ∀ i, 0 < p i) (hb : Budget g p k) (n : ℕ) :
    live d m n p ≤ 2^k * (3/4)^n := by
  induction n generalizing p k with
  | zero =>
    rw [live,pow_zero,mul_one]
    exact one_le_pow₀ (by norm_num)
  | succ n ih =>
    cases k with
    | zero => exact (impossible hb).elim
    | succ k =>
      rw [live,show (2:ℝ)^(k+1) * (3/4)^(n+1) = 3/2*(2^k*(3/4)^n) by ring]
      refine contraction hm hp (by positivity) ?_ ?_
      · exact (ih hp hb).trans (le_of_eq (by ring))
      intro f ha hn
      exact ih (boost_positive d hp f) (decrease hg hb ha hn)

theorem confidence (d : Data ι) (hm : 63 ≤ m) (b : ℕ) :
    2^b * live d m (3*(rounds ι + b)) (fun _ => 1) ≤ 1 := by
  obtain ⟨a,ha⟩ := compressed d id
  have he := geometric hm (g := a) ha (fun _ => one_pos) (start a) (3*(rounds ι+b))
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^b)).trans
  rw [← mul_assoc,← pow_add,add_comm b,pow_mul,← mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.contraction
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.geometric
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.confidence
