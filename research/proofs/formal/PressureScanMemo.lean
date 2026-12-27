import HermiteRule

/-! Rational execution. Memoizing a finite row avoids expanding an elimination tree repeatedly. -/
namespace Kasumi.PressureScan
open Cut Finset

variable {n : ℕ}

structure Held (α : Type*) where
  get : α
  extent : ℕ

def cache {α : Type*} (f : Fin n → α) : Held (Fin n → α) :=
  let A := Array.ofFn f
  ⟨fun j => A[j.val]'(by rw [Array.size_ofFn]; exact j.isLt),n⟩

def tabulate (M : Mat ℚ n) : Held (Mat ℚ n) :=
  let rows := cache (fun i => cache (M i))
  ⟨fun i => (rows.get i).get,n⟩

def memo (n : ℕ) (f : ℕ → ℚ) : Held (ℕ → ℚ) :=
  let g := cache (fun i : Fin n => f i)
  ⟨fun j => if h : j < n then g.get ⟨j,h⟩ else f j,n⟩

theorem cache_eq {α : Type*} (f : Fin n → α) : (cache f).get=f := by
  funext i
  simp [cache]

theorem tabulate_eq (M : Mat ℚ n) : (tabulate M).get=M := by
  simp [tabulate,cache_eq]

theorem memo_eq (n : ℕ) (f : ℕ → ℚ) : (memo n f).get=f := by
  ext i
  simp [memo,cache_eq]

def pivots : (n : ℕ) → Mat ℚ n → Option (Held (Vec ℚ n))
  | 0, _ => none
  | n+1, M =>
    if entry M < 0 then some (cache (join 1 0))
    else if entry M = 0 then
      if pair (row M) (row M) = 0 then
        (pivots n (tail M)).map (fun w => cache (join 0 w.get))
      else some (cache (flare M))
    else (pivots n (tabulate (schur M)).get).map (fun w => cache (lift M w.get))

def checkPivot (n : ℕ) (M : Mat ℚ n) := (pivots n M).map Held.get

def checkLine (A : Line ℚ n) (c : ℚ) : Ordering :=
  match checkPivot n (atValue A c) with
  | none => .eq
  | some u => if q A.1 u < q A.2 u then .lt else .gt

def checkAll : List (Line ℚ n) → ℚ → Ordering
  | [], _ => .eq
  | A::L, c =>
    match checkLine A c with
    | .eq => checkAll L c
    | o => o

theorem same_pivot (M : Mat ℚ n) : checkPivot n M = witness n M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [checkPivot,pivots,witness,tabulate_eq,←ih,←ih]
    have hh (v : Vec ℚ (n+1)) : Option.map Held.get (some (cache v)) = some v :=
      congrArg some (cache_eq v)
    simp only [checkPivot,apply_ite (Option.map Held.get),Option.map_map,
      Function.comp_def,cache_eq,hh]

theorem same_line (A : Line ℚ n) (x : ℚ) : checkLine A x = compareOne A x := by
  rw [checkLine,same_pivot,compareOne]
  cases witness n (atValue A x) <;> rfl

theorem same_check (L : List (Line ℚ n)) : checkAll L = group L := by
  induction L with
  | nil => funext; rfl
  | cons A L ih =>
    funext x
    rw [checkAll,same_line,ih,group]
    cases compareOne A x <;> rfl

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.cache_eq
#print axioms Kasumi.PressureScan.tabulate_eq
#print axioms Kasumi.PressureScan.memo_eq
#print axioms Kasumi.PressureScan.same_pivot
#print axioms Kasumi.PressureScan.same_line
#print axioms Kasumi.PressureScan.same_check
