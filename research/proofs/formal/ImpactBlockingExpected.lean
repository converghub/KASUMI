import ImpactBlockingLaw

/-! Cost including rejected tuples. The finite trajectory recursion gives
exact survival probabilities after each proposal. Their infinite sum is the
expected number of proposals, bounded by twice the accepted-round limit. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

open Filter
open scoped Topology

variable [Fintype ι] [Nonempty ι] [NeZero m] {p : ι → ℕ} {g : Fin 4 → ι} {k : ℕ}

theorem one_step (hm : 63 ≤ m) (hp : ∀ i, 0 < p i) {G : (ι → ℕ) → ℝ}
    (hr : G p ≤ 2*((k:ℝ)+1))
    (ha : ∀ f : Fin m → ι, Accept d p f → (¬ ∀ i, ¬ changes d f i) →
      G (boost d p f) ≤ 2*(k:ℝ)) :
    1 + (∑ f : Fin m → ι, chance p f * after d p f G) ≤ 2*((k:ℝ)+1) := by
  have h1 (f : Fin m → ι) :
      2 * (if Accept d p f then chance p f else 0) + chance p f * after d p f G ≤
        chance p f * (2*((k:ℝ)+1)) := by
    have hc := chance_nonneg p f
    by_cases he : Accept d p f
    · rw [if_pos he,after,if_pos he]
      have hh : (if ∀ i, ¬ changes d f i then 0 else G (boost d p f)) ≤ 2*(k:ℝ) := by
        split
        · positivity
        exact ha f he (by assumption)
      linarith only [mul_le_mul_of_nonneg_left hh hc]
    rw [if_neg he,after,if_neg he,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left hr hc
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun f _ => h1 f)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,probabilities (positive hp),
    one_mul] at h2
  exact (add_le_add_right (probability_half d (positive hp) hm) _).trans h2

theorem work_bound (hm : 63 ≤ m) (hg : score d g = score d id)
    (hp : ∀ i, 0 < p i) (hb : Budget g p k) (n : ℕ) :
    work d m n p ≤ 2*(k:ℝ) := by
  induction n generalizing p k with
  | zero => simp [work]
  | succ n ih =>
    cases k with
    | zero => exact (impossible hb).elim
    | succ k =>
      rw [work_next,Nat.cast_succ]
      refine one_step hm hp (by simpa only [Nat.cast_succ] using ih hp hb) ?_
      intro f ha hn
      exact ih (boost_positive d hp f) (decrease hg hb ha hn)

theorem expected (d : Data ι) (hm : 63 ≤ m) :
    let probability := fun j => live d m j (fun _ => 1)
    Tendsto probability atTop (𝓝 0) ∧ Summable probability ∧
    (∑' j, probability j) ≤ 26 * (((Fintype.card ι).log2:ℝ)+1) := by
  obtain ⟨a,ha⟩ := compressed d id
  let f := fun j => live d m j (fun _ => 1)
  have he (n : ℕ) : (∑ j ∈ Finset.range n, f j) ≤ 2*(rounds ι:ℝ) :=
    work_bound hm (g := a) ha (fun _ => one_pos) (start a) n
  have hs := summable_of_sum_range_le (f := f) (fun j => live_nonneg _ _ _ _) he
  refine ⟨hs.tendsto_atTop_zero,hs,(hs.tsum_le_of_sum_range_le he).trans ?_⟩
  unfold rounds
  push_cast
  exact le_of_eq (by ring)

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.one_step
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.work_bound
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.expected
