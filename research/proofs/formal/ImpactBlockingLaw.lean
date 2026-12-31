import ImpactBlockingPotential

/-! Finite transition law for repeated weighted draws. A rejected tuple
leaves the weights unchanged. An accepted tuple with no violation stops.
All other accepted tuples advance by doubling every violating weight. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

variable [Fintype ι] {p : ι → ℕ} {f : Fin m → ι}

def chance (p : ι → ℕ) (f : Fin m → ι) : ℝ := weight p f / (total p : ℝ)^m

def after (d : Data ι) (p : ι → ℕ) (f : Fin m → ι) (G : (ι → ℕ) → ℝ) : ℝ :=
  if Accept d p f then
    if ∀ i, ¬ changes d f i then 0 else G (boost d p f)
  else G p

def live (d : Data ι) (m : ℕ) : ℕ → (ι → ℕ) → ℝ
  | 0, _ => 1
  | n+1, p => ∑ f : Fin m → ι, chance p f * after d p f (live d m n)

def work (d : Data ι) (m n : ℕ) (p : ι → ℕ) :=
  ∑ j ∈ Finset.range n, live d m j p

theorem chance_nonneg (p : ι → ℕ) (f : Fin m → ι) : 0 ≤ chance p f := by
  unfold chance
  positivity

theorem probabilities (hp : 0 < total p) (m : ℕ) :
    (∑ f : Fin m → ι, chance p f) = 1 := by
  simp only [chance,← Finset.sum_div,← Nat.cast_sum,sum_weight,Nat.cast_pow]
  exact div_self (by positivity)

theorem probability_half [NeZero m] (d : Data ι) (hp : 0 < total p) (hm : 63 ≤ m) :
    (1:ℝ) ≤ 2 * (∑ f : Fin m → ι, if Accept d p f then chance p f else 0) := by
  have h1 : (∑ f : Fin m → ι, if Accept d p f then chance p f else 0) =
      (↑(∑ f : Fin m → ι, if Accept d p f then weight p f else 0) : ℝ) / (total p : ℝ)^m := by
    rw [Nat.cast_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Nat.cast_ite]
    split <;> simp [chance]
  rw [h1,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast half d hp hm

theorem live_nonneg (d : Data ι) (m n : ℕ) (p : ι → ℕ) : 0 ≤ live d m n p := by
  induction n generalizing p with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [live]
    refine Finset.sum_nonneg fun f _ => mul_nonneg (chance_nonneg p f) ?_
    unfold after
    split
    · split
      · exact le_rfl
      exact ih _
    exact ih _

theorem after_sum (d : Data ι) (p : ι → ℕ) (f : Fin m → ι) (n : ℕ) :
    (∑ j ∈ Finset.range n, after d p f (live d m j)) = after d p f (work d m n) := by
  by_cases ha : Accept d p f
  · by_cases hs : ∀ i, ¬ changes d f i <;> simp [ha,hs,after,work]
  simp [ha,after,work]

theorem work_next (d : Data ι) (m n : ℕ) (p : ι → ℕ) :
    work d m (n+1) p =
      1 + ∑ f : Fin m → ι, chance p f * after d p f (work d m n) := by
  rw [work,Finset.sum_range_succ',add_comm]
  simp only [live]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,after_sum]

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.chance_nonneg
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.probabilities
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.probability_half
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.live_nonneg
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.after_sum
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.work_next
