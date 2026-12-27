import ConditionTrack

/-! Total rational decision for arbitrary antitone polynomial bands on the positive semidefinite region. No strictly feasible point or rational root is required. -/
namespace Kasumi.Condition
open Cut Fiber

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {W : ℚ → Ordering}

def attemptAt (L : System n) (S : List Band) (W : ℚ → Ordering)
    (I : Box ℚ) (s j : ℕ) := inspect L S (steps W I (stage s j))

theorem reached (L : System n) (S : List Band) (W : ℚ → Ordering)
    (hi : I.1≤I.2) (s : ℕ) : ∃ j, (attemptAt L S W I s j).isSome=true := by
  obtain ⟨z,hz⟩ := concentrates W hi
  exact (success L S (hz.select (stage s) (fun j =>
    Nat.lt_two_pow_self.le.trans (Nat.le_add_left ..)))).exists

def walk (L : System n) (S : List Band) (W : ℚ → Ordering)
    (I : Box ℚ) (s : ℕ) : Finding :=
  if hi : I.1≤I.2 then
    let j := Nat.find (reached L S W hi s)
    let k := stage s j
    let U := steps W I k
    ⟨(inspect L S U).getD false,k,U⟩
  else ⟨false,0,I⟩

theorem walk_valid (h : Leads L S W) (I : Box ℚ) (s : ℕ) :
    (walk L S W I s).yes=true ↔ Possible L S I := by
  rw [walk]
  split
  · rename_i hi
    let j := Nat.find (reached L S W hi s)
    have hj : (attemptAt L S W I s j).isSome=true := Nat.find_spec (reached L S W hi s)
    change (attemptAt L S W I s j).getD false=true ↔ _
    cases he : attemptAt L S W I s j with
    | none => rw [he] at hj; contradiction
    | some r =>
      exact (inspected (proper W hi (stage s j)) he).trans (traveled h ..)
  rename_i hi
  exact iff_of_false (by simp) (fun ⟨_,hx,_⟩ => hi (box_order hx))

theorem walk_window (h : Leads L S W) (s : ℕ) (hy : (walk L S W I s).yes=true) :
    interval (walk L S W I s).window ⊆ interval I ∧
    Possible L S (walk L S W I s).window := by
  have he := (walk_valid h I s).mp hy
  rw [walk]
  split
  · exact ⟨included W ‹_› _,(traveled h ..).mpr he⟩
  exact ⟨Set.Subset.rfl,he⟩

theorem decidable_bands (hw : RightWay L S) (I : Box ℚ) (s : ℕ) :
    (walk L S (route L S) I s).yes=true ↔ Possible L S I :=
  walk_valid (routed hw) I s

end Kasumi.Condition
#print axioms Kasumi.Condition.reached
#print axioms Kasumi.Condition.walk_valid
#print axioms Kasumi.Condition.walk_window
#print axioms Kasumi.Condition.decidable_bands
