import ImpactBlockingAverage

/-! Double the weights of all violators after each accepted sample. The
total mass grows by a factor of at most 9/8. Until the exact solution is
found, the product on a fixed optimal four-site tuple at least doubles. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

variable {p : ι → ℕ} {f : Fin m → ι} {g : Fin 4 → ι}

def boost (d : Data ι) (p : ι → ℕ) (f : Fin m → ι) (i : ι) : ℕ :=
  p i + if changes d f i then p i else 0

theorem boost_positive (d : Data ι) (hp : ∀ i, 0 < p i) (f : Fin m → ι) :
    ∀ i, 0 < boost d p f i := fun i => (hp i).trans_le (Nat.le_add_right _ _)

theorem doubled (p : ι → ℕ) (h : ∃ j, changes d f (g j)) :
    2 * weight p g ≤ weight (boost d p f) g := by
  obtain ⟨j,hj⟩ := h
  calc
    _ = ∏ k, (if k = j then 2 else 1) * p (g k) := by
      rw [Finset.prod_mul_distrib,Finset.prod_ite_eq']
      simp [weight]
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun k _ => Nat.zero_le _) ?_
      intro k _
      by_cases he : k = j
      · simp [he,boost,hj,two_mul]
      rw [if_neg he,one_mul]
      exact Nat.le_add_right _ _

variable [Fintype ι]

theorem small_sum (ha : Accept d p f) : 8 * total (boost d p f) ≤ 9 * total p := by
  have he : total (boost d p f) = total p + violations d p f := by
    simp only [total,boost,violations,Finset.sum_add_distrib]
  rw [he]
  unfold Accept at ha
  omega

theorem product_le (p : ι → ℕ) (g : Fin 4 → ι) : weight p g ≤ (total p)^4 := by
  calc
    _ ≤ ∏ _ : Fin 4, total p := by
      refine Finset.prod_le_prod (fun k _ => Nat.zero_le _) ?_
      intro k _
      exact Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ = _ := by simp

structure Run (d : Data ι) (p : ℕ → ι → ℕ) (f : ℕ → Fin m → ι) : Prop where
  initial : p 0 = fun _ => 1
  accepted : ∀ k, Accept d (p k) (f k)
  update : ∀ k, p (k+1) = boost d (p k) (f k)

variable {weights : ℕ → ι → ℕ} {draws : ℕ → Fin m → ι}

theorem all_positive (h : Run d weights draws) (k : ℕ) : ∀ i, 0 < weights k i := by
  induction k with
  | zero => rw [h.initial]; exact fun _ => one_pos
  | succ k ih => rw [h.update]; exact boost_positive d ih _

theorem upper_growth (h : Run d weights draws) (k : ℕ) :
    8^k * total (weights k) ≤ 9^k * Fintype.card ι := by
  induction k with
  | zero => simp [total,h.initial]
  | succ k ih =>
    rw [h.update]
    calc
      _ = 8^k * (8 * total (boost d (weights k) (draws k))) := by ring
      _ ≤ 8^k * (9 * total (weights k)) := Nat.mul_le_mul_left _ (small_sum (h.accepted k))
      _ = 9 * (8^k * total (weights k)) := by ring
      _ ≤ 9 * (9^k * Fintype.card ι) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem lower_growth [Nonempty ι] [NeZero m] (h : Run d weights draws)
    (hg : score d g = score d id) {k : ℕ}
    (hn : ∀ j < k, ¬ ∀ i, ¬ changes d (draws j) i) :
    2^k ≤ weight (weights k) g := by
  induction k with
  | zero => simp [weight,h.initial]
  | succ k ih =>
    rw [h.update,pow_succ']
    exact (Nat.mul_le_mul_left 2 (ih (fun j hj => hn j (by omega)))).trans
      (doubled _ (hits hg (hn k (by omega))))

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.boost_positive
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.doubled
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.small_sum
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.product_le
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.all_positive
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.upper_growth
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.lower_growth
