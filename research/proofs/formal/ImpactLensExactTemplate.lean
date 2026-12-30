import ImpactLensExactRational

/-! A checkable geometry certificate for all positive width budgets. It has only three rational inputs and is independent of the flow. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


structure Template where
  h : ℚ
  a : ℚ
  b : ℚ

variable (t : Template)

def geometry := coeff t.h t.a t.b

def clearance := peak (geometry t)-2

def legal : Prop :=
  0 < t.h ∧ 0 ≤ t.a-t.h/2 ∧ t.a+t.h/2 ≤ 1-t.h/2-t.h/2 ∧
    1+t.h/2+t.h/2 ≤ t.b-t.h/2 ∧ t.b+t.h/2 ≤ 2 ∧ determinant (geometry t) ≠ 0

instance : Decidable (legal t) := by unfold legal; infer_instance

variable {t}

def shape (h : legal t) : Shape where
  h := t.h
  a := t.a
  b := t.b
  pos := by exact_mod_cast h.1
  floor := by
    have he := Rat.cast_le (K:=ℝ) |>.mpr h.2.1
    simpa [start] using he
  left := by
    have he := Rat.cast_le (K:=ℝ) |>.mpr h.2.2.1
    simpa [start,finish,low] using he
  right := by
    have he := Rat.cast_le (K:=ℝ) |>.mpr h.2.2.2.1
    simpa [start,finish,high] using he
  roof := by
    have he := Rat.cast_le (K:=ℝ) |>.mpr h.2.2.2.2.1
    simpa [finish] using he

theorem shape_modes (h : legal t) : modes (shape h) = embed (geometry t) := cast_coeff _ _ _

theorem shape_det (h : legal t) : determinant (modes (shape h)) ≠ 0 := by
  rw [shape_modes,←cast_determinant]
  exact_mod_cast h.2.2.2.2.2

theorem shape_peak (h : legal t) :
    peak (modes (shape h)) = (clearance t : ℝ)+2 := by
  rw [shape_modes,←cast_peak,clearance]
  push_cast
  ring

theorem shape_ceiling (h : legal t) {p : ℝ} (hp : 0 < p) :
    amplification (modes (shape h)) p = 1+2/p ↔ (clearance t : ℝ) ≤ p := by
  rw [amplification,shape_peak,show 1+2/p = (p+2)/p by field_simp,
    div_left_inj' hp.ne',max_eq_left_iff,add_le_add_iff_right]

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shape_modes
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shape_det
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shape_peak
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.shape_ceiling
