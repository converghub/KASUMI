import FiberPositive
import FiberZeros

/-! Fraction-free elimination of a polynomial matrix pencil. Positive pivots are certified over a whole interval. All other pivots and their symmetric rows become simultaneous polynomial equality tests. -/
namespace Kasumi.Fiber
open Cut Finset

open PressureScan
variable {n : ℕ}

abbrev PM (n : ℕ) := Fin n → Fin n → Pol

def line (L : Cut.Line ℚ n) : PM n :=
  fun i j => trim [L.2 i j-L.1 i j,L.1 i j]
noncomputable def value (M : PM n) (x : ℝ) : Mat ℝ n := fun i j => E (M i j) x

def project (M : PM n) : Held (PM n) :=
  let a := cache fun i => cache (M i)
  ⟨fun i => (a.get i).get, n⟩

def first (A : PM (n+1)) := A 0 0
def rest (A : PM (n+1)) : PM n := fun i j => A i.succ j.succ
def side (A : PM (n+1)) (i : Fin n) :=
  trim (scale (1/2) (plus (A 0 i.succ) (A i.succ 0)))
def reduce (A : PM (n+1)) : PM n :=
  fun i j => trim (plus (times (first A) (rest A i j)) (scale (-1) (times (side A i) (side A j))))

def vanish (A : PM (n+1)) := first A :: List.ofFn (side A)

theorem on_line (L : Cut.Line ℚ n) (x : ℝ) : value (line L) x=atValue (lr L) x := by
  funext i j
  rw [value,line,trimmed]
  simp [E,atValue,lr,mr]
  ring

theorem projected (M : PM n) : (project M).get=M := by simp [project,cache_eq]

variable (A : PM (n+1)) (x : ℝ)

theorem at_first : E (first A) x=entry (value A x) := rfl
theorem at_rest : value (rest A) x=tail (value A x) := rfl
theorem at_side (i : Fin n) : E (side A i) x=row (value A x) i := by
  rw [side,trimmed,scaled,added]
  simp [row,value]
  ring

theorem at_reduce (h : 0 < entry (value A x)) (i j : Fin n) :
    value (reduce A) x i j=entry (value A x)*schur (value A x) i j := by
  rw [value,reduce,trimmed,added,product,scaled,product,at_first,at_side,at_side]
  change _ * tail (value A x) i j + _ = _
  rw [schur]
  push_cast
  have hp := h.ne'
  field_simp
  ring

theorem at_vanish :
    (∀ p ∈ vanish A, E p x=0) ↔
      entry (value A x)=0 ∧ ∀ i, row (value A x) i=0 := by
  simp [vanish,at_first,List.mem_ofFn,at_side]

end Kasumi.Fiber
#print axioms Kasumi.Fiber.on_line
#print axioms Kasumi.Fiber.projected
#print axioms Kasumi.Fiber.at_first
#print axioms Kasumi.Fiber.at_rest
#print axioms Kasumi.Fiber.at_side
#print axioms Kasumi.Fiber.at_reduce
#print axioms Kasumi.Fiber.at_vanish
