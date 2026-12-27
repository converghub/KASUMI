import CaseForceCubeRound

/-! Encode the independent choices on the seven midpoint rows by one
seven-bit integer. Bit zero belongs to the first midpoint, not to face 0.
No comparison of real numbers is needed by the finite checker. -/
namespace Kasumi.CaseForce.Cube

abbrev Edge := Fin 200
abbrev Cell := Fin 117
abbrev Fixed := Fin 70
abbrev Slot := Fin 7
abbrev Code := Fin 128

def pack : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (pack (fun i : Fin n => f i.succ))

theorem pack_lt {n : ℕ} (f : Fin n → Bool) : pack f < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun i => f i.succ)
    rw [pack,pow_succ]
    cases f 0 <;> simp [Nat.bit] <;> omega

theorem pack_bit {n : ℕ} (f : Fin n → Bool) (j : Fin n) :
    (pack f).testBit j.val = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [pack,Fin.val_zero,Nat.testBit_bit_zero]
    · rw [pack,Fin.val_succ,Nat.testBit_bit_succ]
      exact ih (fun k => f k.succ) i

def coding (f : Slot → Bool) : Code := ⟨pack f, pack_lt f⟩
def bit (s : Code) (j : Slot) : Bool := s.val.testBit j.val

theorem bit_coding (f : Slot → Bool) (j : Slot) : bit (coding f) j = f j := pack_bit f j

theorem bit_ext {s t : Code} (h : ∀ j, bit s j = bit t j) : s = t := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · exact h ⟨i,hi⟩
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le s.isLt hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le t.isLt hle)]

def midpoints : List Edge := [41,69,85,114,125,161,164]
def inexactRows : List Edge := [2,41,55,61,69,85,114,125,161,164,173]
def point (j : Slot) := midpoints[j.val]!
def slot (e : Edge) := (List.finRange 7).find? fun j => point j == e
def awayCode : Code := 6

def useAlt (s : Code) (e : Edge) : Bool :=
  match slot e with
  | some j => bit s j
  | none => false

theorem at_point (j : Slot) : slot (point j) = some j := by
  have h : every (fun i => decide (slot (point i) = some i)) = true := by decide +kernel
  exact of_decide_eq_true ((every_eq _).mp h j)

theorem point_of_slot {e : Edge} {j : Slot} (h : slot e = some j) : point j = e :=
  eq_of_beq (List.find?_some (p:=fun i => point i == e) h)

theorem point_inj : Function.Injective point := by
  intro i j hij
  exact Option.some.inj ((at_point i).symm.trans ((congrArg slot hij).trans (at_point j)))

theorem mapped_bits (e : Edge) :
    ((slot e).isSome = true ↔ e ∈ midpoints) ∧
    (useAlt awayCode e = true ↔ e = 69 ∨ e = 85) ∧ useAlt 0 e = false := by
  have h : every (fun i => decide (((slot i).isSome = true ↔ i ∈ midpoints) ∧
      (useAlt awayCode i = true ↔ i = 69 ∨ i = 85) ∧ useAlt 0 i = false)) = true := by
    decide +kernel
  exact of_decide_eq_true ((every_eq _).mp h e)

def pick (rows : Edge → Row) (s : Code) (e : Edge) := (rows e).pick (useAlt s e)
def testFree (rows : Edge → Row) := every fun e =>
  testRow (rows e) (slot e).isSome (useAlt awayCode e) &&
    decide (((rows e).lift.units ≠ (rows e).x) ↔ e ∈ inexactRows)

def testFixed (rows : Fixed → Row) := every fun e =>
  let r := rows e
  fits r.raw && fits r.stored && fits r.lift &&
    decide (r.stored.units = r.raw.units ∧ r.lift.units = 0)

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.pack_lt
#print axioms Kasumi.CaseForce.Cube.pack_bit
#print axioms Kasumi.CaseForce.Cube.bit_coding
#print axioms Kasumi.CaseForce.Cube.bit_ext
#print axioms Kasumi.CaseForce.Cube.at_point
#print axioms Kasumi.CaseForce.Cube.point_of_slot
#print axioms Kasumi.CaseForce.Cube.point_inj
#print axioms Kasumi.CaseForce.Cube.mapped_bits
