import WindowRule

/-! Generate a quadratic list of constraints from cached translated endpoint data. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}

abbrev Row := ℚ × Profile
def entry (P : Pol) (w : ℚ) (d : Bool) : Row := (w,profile P w d)
def rows (P : Pol) (B : List Span) (d : Bool) :=
  B.map fun r => entry P (if d then r.2 else r.1) d

def tableCell (B : List Span) (v w : Row) : List Rule :=
  if v.1≤w.1 then
    constrain B.length (contained B v.1 w.1) v.2 w.2
  else []

def table (P : Pol) (B : List Span) : List Rule :=
  let right := rows P B true
  (rows P B false).flatMap fun v => right.flatMap fun w => tableCell B v w

theorem cell_pass (ha : Pinned o A x) (l u : ℚ) (B : List Span) :
    let P := fixedPart o
    (∀ r∈tableCell B (entry P l false) (entry P u true), Obeys r x) ↔
      (l≤u → contained B l u + beyond A.points l u ≤ B.length) := by
  by_cases h : l≤u
  · simp [tableCell,entry,h,caps ha]
  simp [tableCell,entry,h]

theorem table_pass (ha : Pinned o A x) (h : Sound B) (he : A.points.length=B.length) :
    (∀ r∈table (fixedPart o) B, Obeys r x) ↔ Compatible A.points B := by
  rw [quota h he]
  simp only [table,List.forall_mem_flatMap,rows,List.forall_mem_map,
    Bool.false_eq_true,if_false,if_true,cell_pass ha]

theorem flat_cap {α β : Type} (s : List α) (f : α → List β) (m : ℕ)
    (h : ∀ i, (f i).length≤m) : (s.flatMap f).length≤s.length*m := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul]
    exact (add_comm ..).le.trans (Nat.add_le_add ih (h i))

theorem table_size (P : Pol) (B : List Span) :
    (table P B).length ≤ 2*B.length^2 := by
  have hs (v w : Row) : (tableCell B v w).length≤2 := by
    unfold tableCell
    split
    · exact two_rules ..
    decide
  apply le_trans (flat_cap _ _ _ fun v => flat_cap _ _ _ (hs v))
  simp only [rows,List.length_map]
  exact le_of_eq (by ring)

end Kasumi.Window
#print axioms Kasumi.Window.cell_pass
#print axioms Kasumi.Window.table_pass
#print axioms Kasumi.Window.flat_cap
#print axioms Kasumi.Window.table_size
