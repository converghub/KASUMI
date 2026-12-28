import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
/-! Decision trees adapted from the KASUMI order-law note.
A query returns one reported coordinate. No continuity, linearity
or fixed set of queries is imposed on the estimator. -/
noncomputable section
namespace OrderLaw.Oracle
variable {ι β : Type*}

/-- The semantics of a deterministic tree of depth at most k.
The continuation indexed by x can use x before making its next query. -/
def Reads : ℕ → ((ι → ℝ) → β) → Prop
  | 0, f => ∀ r r', f r = f r'
  | k+1, f => (∀ r r', f r = f r') ∨
      ∃ (i : ι) (g : ℝ → (ι → ℝ) → β),
        (∀ x, Reads k (g x)) ∧ ∀ r, f r = g (r i) r

variable [DecidableEq ι]

/-- Follow the path taken at r. Changing only the unread entries cannot
change the returned answer. -/
theorem path {k : ℕ} {f : (ι → ℝ) → β} (hf : Reads k f) (r : ι → ℝ) :
    ∃ s : Finset ι, s.card ≤ k ∧ ∀ u, (∀ i ∈ s, u i = r i) → f u = f r := by
  induction k generalizing f with
  | zero =>
    rw [Reads] at hf
    exact ⟨∅, by simp, fun u _ => hf u r⟩
  | succ k ih =>
    rw [Reads] at hf
    rcases hf with hc | ⟨i, g, hg, step⟩
    · exact ⟨∅, by simp, fun u _ => hc u r⟩
    obtain ⟨s, hs, hp⟩ := ih (hg (r i))
    refine ⟨insert i s, (Finset.card_insert_le i s).trans (Nat.succ_le_succ hs), ?_⟩
    intro u hu
    rw [step u, step r, hu i (Finset.mem_insert_self i s)]
    exact hp u (fun j hj => hu j (Finset.mem_insert_of_mem hj))

/-- Any function of at most k fixed entries has such a tree. -/
theorem reads_on {k : ℕ} {f : (ι → ℝ) → β} {s : Finset ι} (hs : s.card ≤ k)
    (h : ∀ r u, (∀ i ∈ s, r i = u i) → f r = f u) : Reads k f := by
  induction k generalizing s f with
  | zero =>
    rw [Reads]
    have he : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact fun r u => h r u (by simp [he])
  | succ k ih =>
    rw [Reads]
    by_cases he : s = ∅
    · exact Or.inl (fun r u => h r u (by simp [he]))
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    refine Or.inr ⟨i, fun x r => f (Function.update r i x), ?_, ?_⟩
    · intro x
      have hc : (s.erase i).card ≤ k :=
        Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hi).trans_le hs)
      apply ih hc
      intro r u hu
      apply h
      intro j hj
      by_cases hji : j = i
      · subst j; simp
      · simp only [Function.update_of_ne hji]
        exact hu j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    · intro r
      simp

variable [Fintype ι]

def value (w r : ι → ℝ) : ℝ := ∑ i, w i * r i

end OrderLaw.Oracle
#print axioms OrderLaw.Oracle.path
#print axioms OrderLaw.Oracle.reads_on
