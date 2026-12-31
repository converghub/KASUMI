import ImpactBlockingSubsets

/-! Accept a subset when at most a violations remain. The proposed choice
a = floor(sqrt n), m = min(n,8a) ensures probability at least one half
in every round, uniformly in the mandatory set. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Outer
open Quadratic Set Sample
open Classical

variable {ι : Type*} {d : Data ι} {s t F : Finset ι} {i : ι} {a m : ℕ}

structure Parameters (n m a : ℕ) : Prop where
  positive : 0 < m
  fits : m ≤ n
  enough : 8*(n-m) ≤ (m+1)*(a+1)

def sampleSize (n : ℕ) := min n (8*n.sqrt)

theorem parameters {n : ℕ} (hn : 0 < n) : Parameters n (sampleSize n) n.sqrt := by
  have hh := Nat.lt_succ_sqrt n
  have hs : 0 < n.sqrt := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hh
    omega
  refine ⟨lt_min hn (by positivity),min_le_left _ _,?_⟩
  unfold sampleSize
  rcases le_total n (8*n.sqrt) with h|h
  · rw [min_eq_left h,Nat.sub_self,mul_zero]
    exact Nat.zero_le _
  rw [min_eq_right h]
  have he : n - 8*n.sqrt ≤ n.sqrt*n.sqrt := by
    rw [Nat.sub_le_iff_le_add]
    nlinarith
  exact (Nat.mul_le_mul_left 8 he).trans (by nlinarith)

variable [Fintype ι]

def Good (d : Data ι) (F s : Finset ι) (a : ℕ) :=
  (violations d (F ∪ s)).card ≤ a

theorem outcomes (h : Parameters (Fintype.card ι) m a) : 0 < (choices ι m).card := by
  apply Finset.card_pos.mpr
  rw [choices,Finset.powersetCard_nonempty,Finset.card_univ]
  exact h.fits

theorem small_mean (h : Parameters (Fintype.card ι) m a) (d : Data ι) (F : Finset ι) :
    2 * (∑ s ∈ choices ι m, (violations d (F ∪ s)).card) ≤ (choices ι m).card * (a+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1 by omega)
  calc
    _ = 2 * ((∑ s ∈ choices ι m, (violations d (F ∪ s)).card) * (m+1)) := by ring
    _ ≤ 2 * ((choices ι m).card * (Fintype.card ι - m) * 4) :=
      Nat.mul_le_mul_left 2 (mean h.positive d F)
    _ = (choices ι m).card * (8 * (Fintype.card ι - m)) := by ring
    _ ≤ (choices ι m).card * ((m+1)*(a+1)) := Nat.mul_le_mul_left _ h.enough
    _ = _ := by ring

theorem half (h : Parameters (Fintype.card ι) m a) (d : Data ι) (F : Finset ι) :
    (choices ι m).card ≤ 2 * (∑ s ∈ choices ι m, if Good d F s a then 1 else 0) := by
  have he (s : Finset ι) : a+1 ≤ (a+1)*(if Good d F s a then 1 else 0) +
      (violations d (F ∪ s)).card := by
    split
    · simp
    rename_i hn
    unfold Good at hn
    omega
  have h1 := Finset.sum_le_sum (s := choices ι m) (fun s _ => he s)
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at h1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a+1 by omega)
  rw [mul_left_comm, mul_comm (a+1) (choices ι m).card]
  have h2 := small_mean h d F
  omega

theorem available (h : Parameters (Fintype.card ι) m a) (d : Data ι) (F : Finset ι) :
    ∃ s ∈ choices ι m, Good d F s a := by
  by_contra! hn
  have he := half h d F
  rw [Finset.sum_ite_of_false hn,Finset.sum_const_zero,mul_zero] at he
  exact not_le.mpr (outcomes h) he

end Kasumi.Impact.Envelope.Blocking.Outer
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.parameters
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.outcomes
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.small_mean
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.half
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.available
