import CaseForceIEEEGrid

/-! Exact integer checks for archived arrays of binary64 operands and differences.
The search for input witnesses is deliberately small. Each proposed exponent
must pass an exact equality and a significand-range test. -/
noncomputable section
namespace Kasumi.CaseForce.Binary64

/-- Common flux denominator of the two archived witness tables. -/
def fluxScale : ℤ :=
  20354078186246987476799587208558421302332614492007130397560903438890979819520

def read (z : ℤ) : ℝ := (z:ℝ) / (fluxScale:ℝ)

theorem flux_pos : 0 < (fluxScale:ℝ) := by norm_num [fluxScale]

theorem read_value {z m : ℤ} {n : ℕ} (h : z * 2^n = m * fluxScale) :
    read z = (m:ℝ) / 2^n := by
  rw [read,div_eq_div_iff flux_pos.ne' (by positivity)]
  exact_mod_cast h

def checkFormat (z : ℤ) : Bool :=
  (List.range 8).any fun d =>
    let a := z * 2^(53+d)
    let m := a / fluxScale
    decide (-(2^53) < m ∧ m < 2^53 ∧ a = m * fluxScale)

theorem read_binary {z : ℤ} (h : checkFormat z = true) : FiniteValue (read z) := by
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hd
  simp only [decide_eq_true_eq] at h
  refine ⟨_, -((53+d:ℕ):ℤ), abs_lt.mpr ⟨h.1,h.2.1⟩, by omega, by omega, ?_⟩
  rw [read_value h.2.2, zpow_neg, zpow_natCast, div_eq_mul_inv]

variable {V E : Type*} (c : Input V E)

/-- Real subtraction and the stored result in the physical flux lattice. -/
def difference64 (e : E) := read (c.v e) - read (c.u e)
def written64 (e : E) := read (c.change e)

def OneOffset (i : E) (b : ℕ) [DecidableEq E] : Prop :=
  ∀ e, FiniteValue (read (c.u e)) ∧ FiniteValue (read (c.v e)) ∧
    FiniteValue (written64 c e) ∧
    written64 c e - difference64 c e = if e = i then 1 / (2:ℝ)^b else 0

def testChanges {m : ℕ} (a : Input V (Fin m)) (i : Fin m) (b : ℕ) : Bool :=
  every fun e =>
    checkFormat (a.u e) && checkFormat (a.v e) && checkFormat (a.change e) &&
    decide (writeDiff a e * 2^b = if e = i then fluxScale else 0)

theorem accept_changes {m : ℕ} (a : Input V (Fin m)) (i : Fin m) (b : ℕ)
    (h : testChanges a i b = true) : OneOffset a i b := by
  simp only [testChanges,every_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  intro e
  obtain ⟨⟨⟨hu,hv⟩,hd⟩,he⟩ := h e
  refine ⟨read_binary hu,read_binary hv,read_binary hd,?_⟩
  have hs : written64 a e - difference64 a e = read (writeDiff a e) := by
    simp only [written64,difference64,read,writeDiff,Int.cast_sub,sub_div]
  rw [hs]
  split_ifs at he ⊢
  · simpa only [Int.cast_one] using read_value (m:=1) (n:=b) (z:=writeDiff a e)
      (by simpa only [one_mul] using he)
  · simpa only [Int.cast_zero,zero_div] using read_value (m:=0) (n:=b) (z:=writeDiff a e)
      (by simpa only [zero_mul] using he)

variable [DecidableEq E] {i : E} {b : ℕ}

theorem unique_discrepancy (h : OneOffset c i b) (e : E) :
    written64 c e ≠ difference64 c e ↔ e = i := by
  rw [←sub_ne_zero, (h e).2.2.2]
  split_ifs with hi
  · exact iff_of_true (by positivity) hi
  · exact iff_of_false (not_not.mpr rfl) hi

theorem strict_off_index (h : OneOffset c i b) (e : E) (hne : e ≠ i) :
    StrictRN (difference64 c e) (written64 c e) := by
  have eq := not_not.mp (mt (unique_discrepancy c h e).mp hne)
  rw [←eq]
  exact representable_exact (h e).2.2.1

theorem offset_input (h : OneOffset c i b) :
    difference64 c i = written64 c i - 1 / 2^b := by
  have hh := (h i).2.2.2
  rw [if_pos rfl] at hh
  linarith only [hh]

end Kasumi.CaseForce.Binary64

#print axioms Kasumi.CaseForce.Binary64.flux_pos
#print axioms Kasumi.CaseForce.Binary64.read_value
#print axioms Kasumi.CaseForce.Binary64.read_binary
#print axioms Kasumi.CaseForce.Binary64.accept_changes
#print axioms Kasumi.CaseForce.Binary64.unique_discrepancy
#print axioms Kasumi.CaseForce.Binary64.strict_off_index
#print axioms Kasumi.CaseForce.Binary64.offset_input
