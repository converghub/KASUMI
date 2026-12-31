import ImpactBlockingFiveRounds

/-! Expected nonnegative charges for independent uniform subset proposals.
A proposal is charged even if rejected. The constant charge one yields the
survival probability at each step. Other charges can account for inner scans. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Outer
open Quadratic Set Sample
open Classical

variable {ι : Type*} {d : Data ι} {s t F : Finset ι} {i : ι} {a m : ℕ}

variable [Fintype ι]

def after (d : Data ι) (a : ℕ) (F s : Finset ι) (G : Finset ι → ℝ) :=
  if Good d F s a then
    if (violations d (F ∪ s)).Nonempty then G (advance d F s) else 0
  else G F

def expense (d : Data ι) (m a : ℕ) (fee : Finset ι → ℝ) : ℕ → Finset ι → ℝ
  | 0, F => (∑ s ∈ choices ι m, fee (F ∪ s)) / (choices ι m).card
  | n+1, F =>
    (∑ s ∈ choices ι m, after d a F s (expense d m a fee n)) / (choices ι m).card

def spent (d : Data ι) (m a : ℕ) (fee : Finset ι → ℝ) (n : ℕ) (F : Finset ι) :=
  ∑ j ∈ Finset.range n, expense d m a fee j F

theorem unit (h : Parameters (Fintype.card ι) m a) (d : Data ι) (F : Finset ι) :
    expense d m a (fun _ => 1) 0 F = 1 := by
  have hh := outcomes h
  rw [expense,Finset.sum_const,nsmul_eq_mul,mul_one,div_self]
  exact (Nat.cast_pos.mpr hh).ne'

theorem nonnegative {fee : Finset ι → ℝ} (hp : 0 < m)
    (hf : ∀ s, s.Nonempty → 0 ≤ fee s) (d : Data ι) (n : ℕ) (F : Finset ι) :
    0 ≤ expense d m a fee n F := by
  induction n generalizing F with
  | zero =>
    rw [expense]
    exact div_nonneg (Finset.sum_nonneg fun s hs => hf _ (present hp hs)) (by positivity)
  | succ n ih =>
    rw [expense]
    refine div_nonneg (Finset.sum_nonneg fun s _ => ?_) (by positivity)
    unfold after
    split
    · split
      · exact ih _
      exact le_rfl
    exact ih _

theorem sum_after (d : Data ι) (a : ℕ) (F s : Finset ι) (G : ℕ → Finset ι → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, after d a F s (G i)) =
      after d a F s (fun x => ∑ i ∈ Finset.range n, G i x) := by
  by_cases ha : Good d F s a
  · by_cases hv : (violations d (F ∪ s)).Nonempty <;> simp [after,ha,hv]
  simp [after,ha]

theorem bill (d : Data ι) (m a : ℕ) (fee : Finset ι → ℝ) (n : ℕ) (F : Finset ι) :
    spent d m a fee (n+1) F =
      (∑ s ∈ choices ι m, (fee (F ∪ s) + after d a F s (spent d m a fee n))) /
        (choices ι m).card := by
  rw [spent,Finset.sum_range_succ',add_comm]
  simp only [expense,← Finset.sum_div]
  rw [Finset.sum_comm,← add_div,← Finset.sum_add_distrib]
  refine congrArg (· / ((choices ι m).card:ℝ)) (Finset.sum_congr rfl fun s _ => ?_)
  rw [sum_after]
  rfl

end Kasumi.Impact.Envelope.Blocking.Outer
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.unit
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.nonnegative
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.sum_after
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.bill
