import CaseForceIEEEEffect
import CaseForceIEEERounding

/-! Kernel-certified binary64 subtraction and opposite frozen error signs
on two archived cylinder graphs. The projection, fluxes and functional
are fixed. Only the subtraction before the lift is varied. -/
namespace Kasumi.CaseForce.Binary64
open Kasumi.PressureWork

theorem contrast_lower_word : other cylinder 7 54 = -4691320899755555 / 2^55 := by
  rw [other_at _ _ contrast_offset,contrast_word]
  norm_num

theorem contrast_down : Down (difference64 cylinder 54) (other cylinder 7 54) := by
  rw [offset_input _ contrast_offset,contrast_word,contrast_lower_word]
  apply down_grid (n:=55)
  · refine ⟨-4691320899755555,-55,?_⟩
    norm_num
  · use -4691320899755555
    norm_num
  · norm_num [abs_div]
  · norm_num
  · norm_num

theorem drag_lower_word : other Drag.cylinder 1 9 = 5485708952184267 / 2^54 := by
  rw [other_at _ _ drag_offset,drag_word]
  norm_num

theorem drag_down : Down (difference64 Drag.cylinder 9) (other Drag.cylinder 1 9) := by
  rw [offset_input _ drag_offset,drag_word,drag_lower_word]
  apply down_grid (n:=54)
  · refine ⟨5485708952184267,-54,?_⟩
    norm_num
  · use 5485708952184267
    norm_num
  · norm_num [abs_div]
  · norm_num
  · norm_num

/-- Strict nearest rounding at every edge. Edge 54 is the sole inexact
subtraction, with positive error 2⁻⁵⁸, one eighth of the local grid spacing.
Selecting the lower neighbor changes the signed error to `8*before−7*after`. -/
theorem contrast_reversal :
    let c := cylinder
    let hw := accept_weights c positive
    B (model c hw) (exact c hw) = vec c.b ∧
    (∀ f, B (model c hw) f = vec c.b →
      (sqN (R (model c hw)) (vec c.u-f) ≤ sqN (R (model c hw)) (vec c.u-exact c hw) ↔
        exact c hw = f)) ∧
    OneOffset c 54 58 ∧
    (∀ e, StrictRN (difference64 c e) (written64 c e)) ∧
    Split c hw 7 :=
  ⟨cylinder_reversal.1,cylinder_reversal.2.1,contrast_offset,contrast_strict,
    split_signs _ _ contrast_offset (by norm_num)
      (fun e => strict_nearest (contrast_strict e)) contrast_down cylinder_reversal.2.2⟩

/-- The only modified subtraction, edge 9, is a midpoint. The upper
neighbor has even significand. The other nearest value changes the signed
drag error to `2*before−after`. -/
theorem drag_reversal :
    let c := Drag.cylinder
    let hw := accept_weights c Drag.positive
    B (model c hw) (exact c hw) = vec c.b ∧
    (∀ f, B (model c hw) f = vec c.b →
      (sqN (R (model c hw)) (vec c.u-f) ≤ sqN (R (model c hw)) (vec c.u-exact c hw) ↔
        exact c hw = f)) ∧
    OneOffset c 9 55 ∧
    Tie (difference64 c 9) (written64 c 9) (other c 1 9) ∧
    (∀ e, (∃ z, Nearest (difference64 c e) z ∧ z ≠ written64 c e) ↔ e = 9) ∧
    Split c hw 1 := by
  refine ⟨Drag.cylinder_reversal.1,Drag.cylinder_reversal.2.1,drag_offset,?_,drag_unique_tie,
    split_signs _ _ drag_offset (by norm_num) drag_rounded drag_down Drag.cylinder_reversal.2.2⟩
  rw [drag_lower_word]
  exact drag_tie

end Kasumi.CaseForce.Binary64

#print axioms Kasumi.CaseForce.Binary64.contrast_lower_word
#print axioms Kasumi.CaseForce.Binary64.contrast_down
#print axioms Kasumi.CaseForce.Binary64.drag_lower_word
#print axioms Kasumi.CaseForce.Binary64.drag_down
#print axioms Kasumi.CaseForce.Binary64.contrast_reversal
#print axioms Kasumi.CaseForce.Binary64.drag_reversal
