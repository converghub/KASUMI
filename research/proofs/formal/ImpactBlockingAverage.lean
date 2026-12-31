import ImpactBlockingDraw

/-! A finite weighted sampling lemma. The mean fraction of violated weight
is at most 4/(m+1). A 63-draw tuple has probability at least one half of
violating at most one eighth of the total weight. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

variable {ι : Type*} {d : Data ι} {m : ℕ}

variable [Fintype ι] {p : ι → ℕ}

def Accept (d : Data ι) (p : ι → ℕ) (f : Fin m → ι) :=
  8 * violations d p f ≤ total p

omit [Fintype ι] in
theorem all_positions [NeZero m] (d : Data ι) (p : ι → ℕ) (f : Fin (m+1) → ι) :
    (∑ j, if critical d f j then weight p f else 0) ≤ 4 * weight p f := by
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (essential d f)

theorem sampling [NeZero m] (d : Data ι) (p : ι → ℕ) :
    (m+1) * (∑ f : Fin m → ι, weight p f * violations d p f) ≤ 4 * total p ^ (m+1) := by
  calc
    _ = ∑ j : Fin (m+1), position d p j := by
      simp only [symmetry d p,first_total,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,smul_eq_mul]
    _ = ∑ f : Fin (m+1) → ι, ∑ j, if critical d f j then weight p f else 0 :=
      Finset.sum_comm
    _ ≤ ∑ f : Fin (m+1) → ι, 4 * weight p f :=
      Finset.sum_le_sum fun f _ => all_positions d p f
    _ = _ := by rw [← Finset.mul_sum,sum_weight]

theorem positive [Nonempty ι] (hp : ∀ i, 0 < p i) : 0 < total p := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (hp i).trans_le (Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))

theorem half [NeZero m] (d : Data ι) (hp : 0 < total p) (hm : 63 ≤ m) :
    total p ^ m ≤ 2 * (∑ f : Fin m → ι, if Accept d p f then weight p f else 0) := by
  let good := ∑ f : Fin m → ι, if Accept d p f then weight p f else 0
  let losses := ∑ f : Fin m → ι, weight p f * violations d p f
  have h1 : 64 * losses ≤ 4 * (total p ^ m * total p) := by
    rw [← pow_succ]
    exact (Nat.mul_le_mul_right losses (show 64 ≤ m+1 by omega)).trans (sampling d p)
  have h2 : total p * (total p ^ m) ≤ total p * good + 8 * losses := by
    unfold good losses
    rw [← sum_weight p m,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => ?_
    split
    · exact Nat.le_add_right _ _
    rename_i hn
    have ht : total p < 8 * violations d p f := not_le.mp hn
    rw [mul_zero,zero_add,mul_comm (total p),mul_left_comm 8]
    exact Nat.mul_le_mul_left _ ht.le
  apply Nat.le_of_mul_le_mul_left _ hp
  change _ ≤ total p * (2 * good)
  rw [mul_left_comm]
  rw [mul_comm _ (total p)] at h1
  omega

theorem available [NeZero m] [Nonempty ι] (d : Data ι) (hp : ∀ i, 0 < p i) (hm : 63 ≤ m) :
    ∃ f : Fin m → ι, Accept d p f := by
  by_contra! hn
  have hh := half d (positive hp) hm
  simp only [if_neg (hn _),Finset.sum_const_zero,mul_zero] at hh
  exact not_le.mpr (pow_pos (positive hp) m) hh

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.all_positions
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.sampling
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.positive
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.half
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.available
