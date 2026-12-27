import CaseForceIEEERead

/-! Directed and faithful binary64 subtraction. A faithful operation selects
either of the two enclosing finite values, which coincide for exact results. -/
noncomputable section
namespace Kasumi.CaseForce.Binary64
open Kasumi.PressureWork

def Down (x y : ℝ) : Prop :=
  FiniteValue y ∧ y ≤ x ∧ ∀ z, FiniteValue z → z ≤ x → z ≤ y

def Up (x y : ℝ) : Prop :=
  FiniteValue y ∧ x ≤ y ∧ ∀ z, FiniteValue z → x ≤ z → y ≤ z

def Faithful (x y : ℝ) : Prop := Down x y ∨ Up x y

theorem down_grid {x y : ℝ} {n : ℕ} (hy : FiniteValue y)
    (aligned : ∃ m : ℤ, y * 2^n = m)
    (safe : (2:ℝ)^52 + |x-y| * 2^n ≤ |x| * 2^n)
    (below : y ≤ x) (close : (x-y) * 2^n < 1) : Down x y := by
  refine ⟨hy,below, fun z hz hzx => ?_⟩
  by_contra! hyz
  have ha : |x-z| ≤ |x-y| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hzx), abs_of_nonneg (sub_nonneg.mpr below)]
    exact sub_le_sub_left hyz.le x
  have gap := competing_gap aligned safe hz hyz.ne' ha
  rw [abs_of_nonneg (sub_nonneg.mpr hyz.le)] at gap
  exact (not_lt.mpr gap) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hzx _) (by positivity)) close)

theorem upper_nearest {x y : ℝ} (h : Nearest x y) (above : x ≤ y) : Up x y := by
  refine ⟨h.1,above,fun z hz hzx => ?_⟩
  have hh := h.2 z hz
  rw [abs_of_nonpos (sub_nonpos.mpr above), abs_of_nonpos (sub_nonpos.mpr hzx)] at hh
  linarith only [hh]

theorem faithful_cases {x a b z : ℝ} (ha : Down x a) (hb : Up x b) :
    Faithful x z ↔ z = a ∨ z = b := by
  constructor
  · rintro (h|h)
    · exact Or.inl (le_antisymm (ha.2.2 z h.1 h.2.1) (h.2.2 a ha.1 ha.2.1))
    · exact Or.inr (le_antisymm (h.2.2 b hb.1 hb.2.1) (hb.2.2 z h.1 h.2.1))
  · rintro (rfl|rfl)
    · exact Or.inl ha
    · exact Or.inr hb

variable {V E : Type*} (c : Input V E)

/-- Extrapolate the physical flux through the real subtraction result.
For the two datasets `r=7` and `r=1` yield the lower neighbor respectively. -/
def other (r : ℝ) : Vec E := difference64 c - r • (written64 c - difference64 c)

variable [DecidableEq E] {i : E} {b : ℕ}

theorem other_at (r : ℝ) (h : OneOffset c i b) :
    other c r i = written64 c i - (1+r) / 2^b := by
  change difference64 c i - r * (written64 c i - difference64 c i) = _
  rw [offset_input _ h]
  ring

theorem other_off (r : ℝ) (h : OneOffset c i b) {e : E} (hne : e ≠ i) :
    other c r e = written64 c e := by
  have eq := not_not.mp (mt (unique_discrepancy c h e).mp hne)
  change difference64 c e - r * (written64 c e - difference64 c e) = _
  rw [eq, sub_self, mul_zero, sub_zero]

theorem directed_upper (h : OneOffset c i b)
    (hr : ∀ e, RoundEven (difference64 c e) (written64 c e)) (e : E) :
    Up (difference64 c e) (written64 c e) := by
  apply upper_nearest (hr e).1
  rw [←sub_nonneg, (h e).2.2.2]
  split_ifs <;> positivity

theorem directed_lower (r : ℝ) (h : OneOffset c i b)
    (hi : Down (difference64 c i) (other c r i)) (e : E) :
    Down (difference64 c e) (other c r e) := by
  by_cases he : e = i
  · exact he.symm ▸ hi
  rw [other_off c r h he]
  have eq := not_not.mp (mt (unique_discrepancy c h e).mp he)
  rw [←eq]
  exact ⟨(h e).2.2.1,le_rfl,fun _ _ hx => hx⟩

theorem only_two (r : ℝ) (h : OneOffset c i b)
    (hu : ∀ e, Up (difference64 c e) (written64 c e))
    (hd : ∀ e, Down (difference64 c e) (other c r e)) (z : Vec E) :
    (∀ e, Faithful (difference64 c e) (z e)) ↔ z = other c r ∨ z = written64 c := by
  constructor
  · intro hz
    have point (e : E) := (faithful_cases (hd e) (hu e)).mp (hz e)
    have eq (e : E) (ne : e ≠ i) : z e = written64 c e := by
      rcases point e with he | he
      · exact he.trans (other_off c r h ne)
      · exact he
    rcases point i with hi|hi
    · left
      ext e
      by_cases he : e = i
      · exact he.symm ▸ hi
      exact (eq e he).trans (other_off c r h he).symm
    · right
      ext e
      by_cases he : e = i
      · exact he.symm ▸ hi
      exact eq e he
  · rintro (rfl|rfl) e
    · exact Or.inl (hd e)
    · exact Or.inr (hu e)

end Kasumi.CaseForce.Binary64

#print axioms Kasumi.CaseForce.Binary64.down_grid
#print axioms Kasumi.CaseForce.Binary64.upper_nearest
#print axioms Kasumi.CaseForce.Binary64.faithful_cases
#print axioms Kasumi.CaseForce.Binary64.other_at
#print axioms Kasumi.CaseForce.Binary64.other_off
#print axioms Kasumi.CaseForce.Binary64.directed_upper
#print axioms Kasumi.CaseForce.Binary64.directed_lower
#print axioms Kasumi.CaseForce.Binary64.only_two
