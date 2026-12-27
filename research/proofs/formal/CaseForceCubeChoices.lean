import CaseForceCubeSource

/-! All nearest subtraction fields, without a restriction to uniform tie
policies. The archive has 200 free faces and 70 prescribed faces. Only the
free coordinates enter the correction problem. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.CaseForce.Binary64 Kasumi.PressureWork

def input (e : Edge) : ℝ := decode (rows e).stored.units - decode (rows e).raw.units
def field (s : Code) : Vec Edge := fun e => decode (pick rows s e)
def Rounded (u : Vec Edge) := ∀ e, Nearest (input e) (u e)

theorem input_eq (e : Edge) : input e = decode (rows e).x := (decode_sub _ _).symm

theorem even_eq (e : Edge) : field 0 e = decode (rows e).lift.units := by
  rw [field,pick,Row.pick,(mapped_bits e).2.2,if_neg Bool.false_ne_true]

theorem words (e : Edge) :
    RowFacts (rows e) (slot e).isSome (useAlt awayCode e) ∧
      ((rows e).lift.units ≠ (rows e).x ↔ e ∈ inexactRows) := by
  have h := (every_eq _).mp words_ok e
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨accept_row h.1,h.2⟩

theorem fixed (e : Fixed) :
    let r := fixedRows e
    FiniteValue (decode r.raw.units) ∧ FiniteValue (decode r.stored.units) ∧
    decode r.lift.units = 0 ∧
    StrictRN (decode r.stored.units - decode r.raw.units) (decode r.lift.units) := by
  have h := (every_eq _).mp fixed_ok e
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hy⟩,hd⟩,he,hz⟩ := h
  refine ⟨finite_word hx,finite_word hy,?_,?_⟩
  · rw [hz,decode,Int.cast_zero,zero_div]
  · rw [← decode_sub,he,sub_self,←hz]
    exact representable_exact (finite_word hd)

theorem to_even (e : Edge) : RoundEven (input e) (field 0 e) := by
  rw [input_eq,even_eq]
  exact (words e).1.toEven

theorem to_away (e : Edge) : RoundAway (input e) (field awayCode e) := by
  rw [input_eq]
  exact (words e).1.toAway

theorem midpoint (e : Edge) (h : (slot e).isSome = true) :
    Tie (input e) (field 0 e) (decode (rows e).alt.units) := by
  rw [input_eq,even_eq]
  exact (words e).1.tie h

theorem off_midpoint (e : Edge) (h : (slot e).isSome = false) :
    StrictRN (input e) (field 0 e) := by
  rw [input_eq,even_eq]
  exact (words e).1.strict h

theorem face_census (e : Edge) :
    FiniteValue (decode (rows e).raw.units) ∧ FiniteValue (decode (rows e).stored.units) ∧
    (field 0 e ≠ input e ↔ e ∈ inexactRows) ∧
    ((∃ z, Nearest (input e) z ∧ z ≠ field 0 e) ↔ e ∈ midpoints) ∧
    (e ∉ midpoints → StrictRN (input e) (field 0 e)) ∧
    (field awayCode e ≠ field 0 e ↔ e = 69 ∨ e = 85) := by
  have hm := (mapped_bits e).1
  have hs (h : e ∉ midpoints) : StrictRN (input e) (field 0 e) :=
    off_midpoint e (Bool.eq_false_iff.mpr (mt hm.mp h))
  refine ⟨(words e).1.raw,(words e).1.stored,?_,?_,hs,?_⟩
  · rw [input_eq,even_eq,ne_eq,decode_inj.eq_iff]
    exact (words e).2
  · constructor
    · rintro ⟨z,hz,hne⟩
      by_contra h
      exact hne (strict_only (hs h) hz)
    · intro h
      have ht := midpoint e (hm.mpr h)
      exact ⟨_,(ht.2.1 _).mpr (.inr rfl),ht.1⟩
  · rw [← (mapped_bits e).2.1]
    by_cases ha : useAlt awayCode e = true
    · have ht : (slot e).isSome = true := by
        unfold useAlt at ha
        cases h : slot e <;> simp [h] at ha ⊢
      have hn := (midpoint e ht).1
      rw [field,pick,Row.pick,if_pos ha]
      exact iff_of_true hn ha
    · rw [field,pick,Row.pick,if_neg ha,even_eq]
      exact iff_of_false (not_not.mpr rfl) ha

theorem at_bit (s : Code) (j : Slot) :
    field s (point j) = if bit s j then decode (rows (point j)).alt.units else field 0 (point j) := by
  rw [even_eq,field,pick,useAlt,at_point]
  simp only [Row.pick,apply_ite decode]

theorem at_strict (s : Code) {e : Edge} (h : slot e = none) : field s e = field 0 e := by
  rw [even_eq,field,pick,useAlt,h]
  rfl

theorem fields_nearest (s : Code) : Rounded (field s) := by
  intro e
  cases h : slot e with
  | none =>
    rw [at_strict _ h]
    exact (to_even e).1
  | some j =>
    have ht := midpoint (point j) (by rw [at_point]; rfl)
    rw [←point_of_slot h,at_bit]
    apply (ht.2.1 _).mpr
    split_ifs <;> simp

theorem fields_injective : Function.Injective field := by
  intro s t he
  apply bit_ext
  intro j
  have hn := (midpoint (point j) (by rw [at_point]; rfl)).1
  have hj := congrFun he (point j)
  rw [at_bit s,at_bit t] at hj
  cases h : bit s j <;> cases k : bit t j <;> simp [h,k,hn,Ne.symm hn] at hj ⊢

theorem fields_cover (u : Vec Edge) (h : Rounded u) : ∃ s, field s = u := by
  classical
  let f : Slot → Bool := fun j => decide (u (point j) ≠ field 0 (point j))
  refine ⟨coding f,?_⟩
  funext e
  cases k : slot e with
  | none =>
    rw [at_strict _ k]
    exact (strict_only (off_midpoint e (by rw [k]; rfl)) (h e)).symm
  | some j =>
    have ht := midpoint (point j) (by rw [at_point]; rfl)
    have pair := (ht.2.1 _).mp (h (point j))
    rw [←point_of_slot k,at_bit,bit_coding]
    simp only [f,decide_eq_true_eq]
    split_ifs with hn
    · exact (pair.resolve_left hn).symm
    exact (not_not.mp hn).symm

def modes : Code ≃ {u : Vec Edge // Rounded u} :=
  Equiv.ofBijective (fun s => ⟨field s,fields_nearest s⟩) (by
    constructor
    · intro s t h
      exact fields_injective (congrArg Subtype.val h)
    · intro u
      obtain ⟨s,hs⟩ := fields_cover u.val u.property
      exact ⟨s,Subtype.ext hs⟩)

theorem count_nearest : Nat.card {u : Vec Edge // Rounded u} = 128 := by
  rw [←Nat.card_congr modes,Nat.card_eq_fintype_card,Fintype.card_fin]

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.input_eq
#print axioms Kasumi.CaseForce.Cube.even_eq
#print axioms Kasumi.CaseForce.Cube.words
#print axioms Kasumi.CaseForce.Cube.fixed
#print axioms Kasumi.CaseForce.Cube.to_even
#print axioms Kasumi.CaseForce.Cube.to_away
#print axioms Kasumi.CaseForce.Cube.midpoint
#print axioms Kasumi.CaseForce.Cube.off_midpoint
#print axioms Kasumi.CaseForce.Cube.face_census
#print axioms Kasumi.CaseForce.Cube.at_bit
#print axioms Kasumi.CaseForce.Cube.at_strict
#print axioms Kasumi.CaseForce.Cube.fields_nearest
#print axioms Kasumi.CaseForce.Cube.fields_injective
#print axioms Kasumi.CaseForce.Cube.fields_cover
#print axioms Kasumi.CaseForce.Cube.count_nearest
