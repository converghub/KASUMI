import ImpactOpticsEndpoints
import ImpactOpticsRepair

/-! Replace the one-material mask by an inner mask that also observes the first eighth of the upper layer. The limiting matrix retains the optimal drag contrast. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)


def extra {K : Type} [Field K] (h : K) : Modes K := coeff h (1-3*h/2) (9/8)

theorem at_zero : decodeRows limitMatrix 0 = idealRows 0 := by
  funext i j
  by_cases h : i = 0
  · subst i
    rfl
  rw [←other limitMatrix 1 i h,match_limit]
  fin_cases i <;> first | contradiction | rfl

theorem extra_values :
    (extra (0:ℝ)).a = 9/16 ∧ (extra (0:ℝ)).b = 1 ∧ (extra (0:ℝ)).c = 31/512 := by
  norm_num [extra,coeff]

theorem pivot_limit : pivot limitMatrix (extra 0) = 481/512 := by
  rw [pivot,at_zero]
  simp [reimage,basis,extra_values.1,extra_values.2.1,extra_values.2.2,idealRows]
  norm_num

theorem denominator : reimage (idealRows 0) (extra 0) 4 = 481/512 := by
  rw [←at_zero]
  exact pivot_limit

set_option maxHeartbeats 950000 in
theorem scaled (i j : Fin 5) :
    normalized contrast i j = contrast*adjusted limitMatrix (extra 0) 0 i j := by
  have hc := contrast_range.1
  simp only [adjusted,at_zero,changeRow,fixup,denominator]
  fin_cases i <;> fin_cases j <;>
    simp [reimage,basis,extra_values.1,extra_values.2.1,extra_values.2.2,idealRows,
      normalized] <;> field_simp <;> ring

theorem limit_safe : safeRows (adjusted limitMatrix (extra 0) 0) (2/contrast) :=
  divide_rows contrast_range.1 guard_normalized scaled

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.at_zero
#print axioms Kasumi.Impact.Port.Optics.extra_values
#print axioms Kasumi.Impact.Port.Optics.pivot_limit
#print axioms Kasumi.Impact.Port.Optics.denominator
#print axioms Kasumi.Impact.Port.Optics.scaled
#print axioms Kasumi.Impact.Port.Optics.limit_safe
