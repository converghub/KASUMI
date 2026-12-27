import CaseForceIEEERead
import CaseForceCylinder
import CaseForceDrag

/-! The 86 and 45 actual subtractions are checked by kernel reduction. -/
namespace Kasumi.CaseForce.Binary64

theorem test_contrast : testChanges cylinder 54 58 = true := by decide +kernel
theorem test_drag : testChanges Drag.cylinder 9 55 = true := by decide +kernel

theorem contrast_offset : OneOffset cylinder 54 58 :=
  accept_changes _ _ _ test_contrast

theorem drag_offset : OneOffset Drag.cylinder 9 55 :=
  accept_changes _ _ _ test_drag

theorem contrast_word : written64 cylinder 54 = -4691320899755554 / 2^55 := by
  have h : cylinder.change 54 * 2^55 = (-4691320899755554:ℤ) * fluxScale := by
    decide +kernel
  simpa only [Int.cast_neg,Int.cast_ofNat] using read_value h

theorem drag_word : written64 Drag.cylinder 9 = 5485708952184268 / 2^54 := by
  have h : Drag.cylinder.change 9 * 2^54 = (5485708952184268:ℤ) * fluxScale := by
    decide +kernel
  simpa only [Int.cast_ofNat] using read_value h

end Kasumi.CaseForce.Binary64

#print axioms Kasumi.CaseForce.Binary64.test_contrast
#print axioms Kasumi.CaseForce.Binary64.test_drag
#print axioms Kasumi.CaseForce.Binary64.contrast_offset
#print axioms Kasumi.CaseForce.Binary64.drag_offset
#print axioms Kasumi.CaseForce.Binary64.contrast_word
#print axioms Kasumi.CaseForce.Binary64.drag_word
