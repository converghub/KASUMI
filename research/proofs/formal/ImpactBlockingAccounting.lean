import ImpactBlockingSpend

/-! Expected work bound including rejected samples. A uniform charge bound
C for subproblems costs at most 10C in total, since at most five accepted
rounds suffice and at least half of the subsets are acceptable each time. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Outer
open Quadratic Set Sample
open Classical

variable {ι : Type*} {d : Data ι} {s t F : Finset ι} {i : ι} {a m : ℕ}

variable [Fintype ι] {C : ℝ} {fee : Finset ι → ℝ}

theorem average (hp : Parameters (Fintype.card ι) m a) (hc : 0 ≤ C)
    (d : Data ι) (F : Finset ι) (G : Finset ι → ℝ) (R : ℝ) (hr : 0 ≤ R)
    (hf : ∀ s ∈ choices ι m, fee (F ∪ s) ≤ C)
    (h1 : G F ≤ 2*(R+1)*C)
    (h2 : ∀ s ∈ choices ι m, Good d F s a → (violations d (F ∪ s)).Nonempty →
      G (advance d F s) ≤ 2*R*C) :
    (∑ s ∈ choices ι m, (fee (F ∪ s) + after d a F s G)) / (choices ι m).card ≤
      2*(R+1)*C := by
  have ht (s : Finset ι) (hs : s ∈ choices ι m) :
      (2*C)*(if Good d F s a then 1 else 0) + (fee (F ∪ s) + after d a F s G) ≤
        C+2*(R+1)*C := by
    by_cases ha : Good d F s a
    · rw [if_pos ha,after,if_pos ha]
      have he : (if (violations d (F ∪ s)).Nonempty then G (advance d F s) else 0) ≤
          2*R*C := by
        split
        · exact h2 s hs ha (by assumption)
        positivity
      linarith only [he,hf s hs]
    rw [if_neg ha,after,if_neg ha]
    linarith only [h1,hf s hs]
  have hv : ((choices ι m).card:ℝ) ≤ 2 * (∑ s ∈ choices ι m, if Good d F s a then 1 else 0) := by
    exact_mod_cast half hp d F
  have hu := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hu
  rw [div_le_iff₀ (Nat.cast_pos.mpr (outcomes hp))]
  linarith only [hu,mul_le_mul_of_nonneg_right hv hc]

variable [Nonempty ι] {g : Fin 4 → ι}

theorem expenditure (hp : Parameters (Fintype.card ι) m a) (hc : 0 ≤ C)
    (hf : ∀ s, s.Nonempty → s.card ≤ 4*a+m → fee s ≤ C)
    (hg : score d g = score d id) (hl : Level g a F) (n : ℕ) :
    spent d m a fee n F ≤ 2*((missing g F:ℝ)+1)*C := by
  induction n generalizing F with
  | zero => rw [spent,Finset.range_zero,Finset.sum_empty]; positivity
  | succ n ih =>
    rw [bill]
    refine average hp hc d F _ _ (by positivity)
      (fun _ hs => hf _ (present hp.positive hs) (subproblem_size hl hs)) (ih hl) ?_
    intro s hs ha hv
    have hn := present (F := F) hp.positive hs
    have he := exists_hit hg hn hv
    have hh : (missing g (advance d F s):ℝ) + 1 ≤ (missing g F:ℝ) := by
      exact_mod_cast (show missing g (advance d F s)+1 ≤ missing g F from he)
    exact (ih (maintained hg hn ha hl)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hc)

theorem bound (hp : Parameters (Fintype.card ι) m a) (hc : 0 ≤ C)
    (hf : ∀ s, s.Nonempty → s.card ≤ 4*a+m → fee s ≤ C)
    (hn : ∀ s, s.Nonempty → 0 ≤ fee s) (d : Data ι) :
    let f := fun n => expense d m a fee n ∅
    Summable f ∧ (∑' n, f n) ≤ 10*C := by
  obtain ⟨g,hg⟩ := Sample.compressed d id
  let f := fun n => expense d m a fee n ∅
  have he (n : ℕ) : (∑ i ∈ Finset.range n, f i) ≤ 10*C := by
    apply (expenditure hp hc hf (g := g) hg (initial_level g a) n).trans
    have hi : (missing g ∅:ℝ) ≤ 4 := by exact_mod_cast initial g
    exact mul_le_mul_of_nonneg_right (by linarith) hc
  have hs := summable_of_sum_range_le (f := f)
    (fun j => nonnegative hp.positive hn d j ∅) he
  exact ⟨hs,hs.tsum_le_of_sum_range_le he⟩

end Kasumi.Impact.Envelope.Blocking.Outer
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.average
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.expenditure
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.bound
