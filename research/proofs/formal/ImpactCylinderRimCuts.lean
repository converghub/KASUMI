import ImpactCylinderRimCost

/-! Two median cuts of the quadratic shear densities. They balance the
nuisance heats across the left and right pieces while retaining the
largest possible drag contrast. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def cutLow := ((1/2:ℝ) ^ ((3:ℝ)⁻¹))
def cutHigh := ((9/2:ℝ) ^ ((3:ℝ)⁻¹))
def contrast := cutLow + cutHigh - 2
def dragFloor (p : ℝ) := 2/(p*contrast)
def globalFloor (p : ℝ) := max (1+2/p) (dragFloor p)

theorem cut_low_cube : cutLow^3 = 1/2 := by
  simpa [cutLow] using Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ) ≤ 1/2) (by decide : 3 ≠ 0)

theorem cut_high_cube : cutHigh^3 = 9/2 := by
  simpa [cutHigh] using Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ) ≤ 9/2) (by decide : 3 ≠ 0)

theorem cut_low_bounds : cutLow ∈ Ioo (3/4:ℝ) (4/5) := by
  have hx : 0 < cutLow := by unfold cutLow; positivity
  constructor
  · by_contra! h
    have hh := pow_le_pow_left₀ hx.le h 3
    rw [cut_low_cube] at hh
    norm_num at hh
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5) h 3
  rw [cut_low_cube] at hh
  norm_num at hh

theorem cut_high_bounds : cutHigh ∈ Ioo (8/5:ℝ) (5/3) := by
  have hx : 0 < cutHigh := by unfold cutHigh; positivity
  constructor
  · by_contra! h
    have hh := pow_le_pow_left₀ hx.le h 3
    rw [cut_high_cube] at hh
    norm_num at hh
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/3) h 3
  rw [cut_high_cube] at hh
  norm_num at hh

theorem cut_intervals : cutLow ∈ Ioo (0:ℝ) 1 ∧ cutHigh ∈ Ioo (1:ℝ) 2 := by
  obtain ⟨a,b⟩ := cut_low_bounds
  obtain ⟨c,d⟩ := cut_high_bounds
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem contrast_range : 0 < contrast ∧ contrast < 1/2 := by
  obtain ⟨a,b⟩ := cut_low_bounds
  obtain ⟨c,d⟩ := cut_high_bounds
  unfold contrast
  constructor <;> linarith

theorem global_floor_iff {p : ℝ} (hp : 0 < p) :
    globalFloor p = 1+2/p ↔ 2/contrast-2 ≤ p := by
  rw [globalFloor,max_eq_left_iff,dragFloor,mul_comm p contrast,← div_div,
    show 1+2/p = (p+2)/p by field_simp,div_le_div_iff_of_pos_right hp]
  constructor <;> intro h <;> linarith

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.cut_low_cube
#print axioms Kasumi.Impact.Atlas.Cylinder.cut_high_cube
#print axioms Kasumi.Impact.Atlas.Cylinder.cut_low_bounds
#print axioms Kasumi.Impact.Atlas.Cylinder.cut_high_bounds
#print axioms Kasumi.Impact.Atlas.Cylinder.cut_intervals
#print axioms Kasumi.Impact.Atlas.Cylinder.contrast_range
#print axioms Kasumi.Impact.Atlas.Cylinder.global_floor_iff
