import ImpactLensExactBisection
import ImpactCylinderRimIdeal

/-! The limiting geometric matrix is invertible. Its drag row gives the largest cost among the last four rows. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def limitMatrix : Modes ℝ :=
  ⟨(1+contrast)/2,1/2,1/2,(1-contrast)/2,1/2,1/2,1/2,1⟩

theorem parameter_limit : coeff 0 cutLow cutHigh = limitMatrix := by
  simp [coeff,limitMatrix,show contrast = cutLow+cutHigh-2 from rfl,cut_low_cube,cut_high_cube]
  repeat' constructor
  all_goals ring

theorem det_limit : determinant limitMatrix = -contrast/2 := by
  unfold determinant
  simp only [limitMatrix]
  ring

theorem det_limit_ne : determinant limitMatrix ≠ 0 := by
  rw [det_limit]
  exact div_ne_zero (neg_ne_zero.mpr contrast_range.1.ne') (by norm_num)

theorem drag_limit (j : Fin 5) : dragRow limitMatrix j / determinant limitMatrix =
    idealRows 1 1 j := by
  have h := contrast_range.1
  rw [div_eq_iff det_limit_ne,det_limit]
  fin_cases j <;> simp [dragRow,row,limitMatrix,idealRows] <;> first | ring1 | (field_simp; ring)

theorem fluid_limit (j : Fin 5) : fluidRow limitMatrix j / determinant limitMatrix =
    idealRows 1 2 j := by
  have h := contrast_range.1
  rw [div_eq_iff det_limit_ne,det_limit]
  fin_cases j <;> simp [fluidRow,row,limitMatrix,idealRows] <;> first | ring1 | (field_simp; ring)

theorem solid_limit (j : Fin 5) : solidRow limitMatrix j / determinant limitMatrix =
    idealRows 1 3 j := by
  have h := contrast_range.1
  rw [div_eq_iff det_limit_ne,det_limit]
  fin_cases j <;> simp [solidRow,row,limitMatrix,idealRows] <;> first | ring1 | (field_simp; ring)

theorem match_limit (i j : Fin 5) : decodeRows limitMatrix 1 i j = idealRows 1 i j := by
  fin_cases i
  · rfl
  · exact drag_limit j
  · exact fluid_limit j
  · exact solid_limit j
  change -shockRow 0 j - _ - _ - _ = _
  simp only [drag_limit,fluid_limit,solid_limit]
  fin_cases j <;> simp [shockRow,idealRows] <;> ring

theorem limiting_cost (i : Fin 5) (hi : i ≠ 0) :
    massCost limitMatrix 0 i = rowCost 1 i := by
  rw [←nonshock limitMatrix hi 1]
  simpa [massCost,match_limit] using ideal_norm one_pos i

theorem limiting_peak : peak limitMatrix = 2/contrast := by
  apply le_antisymm
  · apply (threshold _ _).mpr
    intro i hi
    rw [limiting_cost i hi]
    simpa [dragFloor] using row_dominated one_pos i hi
  have hu := (threshold limitMatrix _).mp le_rfl 1 (by decide)
  rw [limiting_cost _ (by decide)] at hu
  simpa [rowCost,dragFloor] using hu

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.parameter_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.det_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.det_limit_ne
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.drag_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.fluid_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.solid_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.match_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.limiting_cost
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.limiting_peak
