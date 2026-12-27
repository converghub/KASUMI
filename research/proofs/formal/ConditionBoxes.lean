import ConditionBands

/-! Width and nestedness for a bisection driven by any rational comparison. These are the geometric steps of FiberBisect and FiberFocus with the comparison kept abstract. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable (W : ℚ → Ordering) {I : Box ℚ}

def steps (I : Box ℚ) (k : ℕ) := bisect W false k I
def halve (I : Box ℚ) :=
  if moveRight false (W (mid I)) then (mid I,I.2) else (I.1,mid I)

theorem steps_succ (I : Box ℚ) (k : ℕ) :
    steps W I (k+1) = halve W (steps W I k) := by
  rw [steps,bisect]
  rfl

theorem halves (h : I.1 ≤ I.2) :
    I.1 ≤ (halve W I).1 ∧ (halve W I).1 ≤ (halve W I).2 ∧ (halve W I).2 ≤ I.2 ∧
    width (halve W I) = width I/2 := by
  unfold halve
  split <;> simp only [width,mid] <;> constructor <;> repeat' first | constructor | linarith

variable (hi : I.1 ≤ I.2)
include hi
theorem proper (k : ℕ) : (steps W I k).1 ≤ (steps W I k).2 := by
  induction k with
  | zero => exact hi
  | succ k ih => rw [steps_succ]; exact (halves W ih).2.1

theorem narrows (k : ℕ) : (width (steps W I k):ℝ)=(width I:ℝ)/2^k := by
  induction k with
  | zero => simp [steps,bisect]
  | succ k ih =>
    rw [steps_succ,(halves W (proper W hi k)).2.2.2,Rat.cast_div,Rat.cast_ofNat,ih,pow_succ]
    ring

theorem nested (k j : ℕ) : (steps W I k).1 ≤ (steps W I j).2 := by
  have hl : Monotone (fun i => (steps W I i).1) := by
    apply monotone_nat_of_le_succ
    intro i
    simp only [steps_succ]
    exact (halves W (proper W hi i)).1
  have hu : Antitone (fun i => (steps W I i).2) := by
    apply antitone_nat_of_succ_le
    intro i
    simp only [steps_succ]
    exact (halves W (proper W hi i)).2.2.1
  rcases le_total k j with h|h
  · exact (hl h).trans (proper W hi j)
  exact (proper W hi k).trans (hu h)

theorem concentrates : ∃ z, Focus (steps W I) z := by
  let f : ℕ → ℝ := fun i => ((steps W I i).1:ℝ)
  have hb (i : ℕ) : ∀ x ∈ Set.range f, x ≤ ((steps W I i).2:ℝ) := by
    rintro x ⟨k,rfl⟩
    unfold f
    exact_mod_cast nested W hi k i
  refine ⟨sSup (Set.range f),?_,?_⟩
  · intro k
    exact ⟨le_csSup ⟨_,hb 0⟩ (Set.mem_range_self (f:=f) k),
      csSup_le (Set.range_nonempty _) (hb k)⟩
  intro δ hδ
  simp only [narrows W hi]
  exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop
    (width I:ℝ)).eventually_lt_const hδ

end Kasumi.Condition
#print axioms Kasumi.Condition.steps_succ
#print axioms Kasumi.Condition.halves
#print axioms Kasumi.Condition.proper
#print axioms Kasumi.Condition.narrows
#print axioms Kasumi.Condition.nested
#print axioms Kasumi.Condition.concentrates
