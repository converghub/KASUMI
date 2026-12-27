import FiberAttempt

/-! An executable total decision for simultaneous, possibly singular, univariate rational affine matrix inequalities on any closed rational box. The starting depth is only a performance parameter. -/
namespace Kasumi.Fiber
open Cut Finset

variable {n : ℕ} (L : System n) (I : Box ℚ) (start : ℕ)
structure Finding where
  yes : Bool
  count : ℕ
  window : Box ℚ
  deriving Repr

def decision : Finding :=
  if hi : I.1 ≤ I.2 then
    let k := Nat.find (terminates L I start hi)
    let m := stage start k
    let U := bis L I m
    ⟨(localTest L U).getD false,m,U⟩
  else ⟨false,0,I⟩

theorem smaller {k : ℕ} (hi : I.1 ≤ I.2) :
    interval (bis L I k) ⊆ interval I := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    rw [bis_succ]
    have h := halves L (ordered L hi k)
    exact Set.Subset.trans (Set.Icc_subset_Icc (by exact_mod_cast h.1) (by exact_mod_cast h.2.2.1)) ih

theorem decides :
    (decision L I start).yes=true ↔ Solvable L I := by
  rw [decision]
  split
  · rename_i hi
    let k := Nat.find (terminates L I start hi)
    have hk : (attempt L I start k).isSome=true := Nat.find_spec (terminates L I start hi)
    change (attempt L I start k).getD false=true ↔ _
    cases he : attempt L I start k with
    | none => rw [he] at hk; contradiction
    | some r => exact attempt_valid L I start hi k he
  rename_i hn
  exact iff_of_false (by simp) (fun ⟨_,hx,_⟩ => hn (box_order hx))

theorem pinpoint (h : (decision L I start).yes=true) :
    interval (decision L I start).window ⊆ interval I ∧ Solvable L (decision L I start).window := by
  have hp := (decides L I start).mp h
  rw [decision]
  split
  · rename_i hi
    exact ⟨smaller _ _ hi,(invariant ..).mpr hp⟩
  exact ⟨Set.Subset.rfl,hp⟩

end Kasumi.Fiber
#print axioms Kasumi.Fiber.smaller
#print axioms Kasumi.Fiber.decides
#print axioms Kasumi.Fiber.pinpoint
