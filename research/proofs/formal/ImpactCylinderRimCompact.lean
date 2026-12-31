import ImpactCylinderRimRamp

/-! A five-reading design with a global cap on the chamber half-width.
Each of the last two profiles combines two pieces supported on opposite
sides of the seam, so the cap holds on the entire real line. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def masks : Fin 5 → ℝ → ℝ :=
  ![fun _ => 0,fun _ => 1,fun y => rise (y-1),
    fun y => 1-rise y + bulge (rise (y-1)),fun y => bulge (rise y) + rise (y-1)]

theorem masks_smooth (j : Fin 5) : ContDiff ℝ 1 (masks j) := by
  have h : ContDiff ℝ 1 (fun y => rise (y-1)) :=
    rise_smooth.comp (contDiff_id.sub contDiff_const)
  have h₀ := rise_smooth
  have hb : ContDiff ℝ 1 bulge :=
    (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)
  fin_cases j
  · exact contDiff_const
  · exact contDiff_const
  · exact h
  · exact (contDiff_const.sub h₀).add (hb.comp h)
  exact (hb.comp h₀).add h

theorem masks_lower (y : ℝ) (h : y ≤ 1) :
    (fun j => masks j y) = ![0,1,0,1-rise y,bulge (rise y)] := by
  funext j
  fin_cases j <;> simp [masks,rise_before (sub_nonpos.mpr h),bulge]

theorem masks_upper (y : ℝ) (h : 1 ≤ y) :
    (fun j => masks j y) = ![0,1,rise (y-1),bulge (rise (y-1)),rise (y-1)] := by
  funext j
  fin_cases j <;> simp [masks,rise_after h,bulge]

theorem masks_range (j : Fin 5) (y : ℝ) : masks j y ∈ Icc (0:ℝ) 1 := by
  have h₀ := rise_range y
  have h₁ := rise_range (y-1)
  rcases le_total y 1 with h|h
  · rw [congrFun (masks_lower y h) j]
    have hc : 1 - rise y ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h₀.2,sub_le_self _ h₀.1⟩
    fin_cases j <;> simp [hc,bulge_range h₀]
  rw [congrFun (masks_upper y h) j]
  fin_cases j <;> simp [h₁,bulge_range h₁]

def compactLens (p : ℝ) (hp : 0 < p) (j : Fin 5) : Lens where
  span := fun y => 1 + p * masks j y
  smooth := contDiff_const.add (contDiff_const.mul (masks_smooth j))
  positive := fun y => add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp.le (masks_range j y).1)

theorem global_cap {p : ℝ} (hp : 0 < p) (j : Fin 5) (y : ℝ) :
    (compactLens p hp j).span y ∈ Icc (1:ℝ) (1+p) := by
  obtain ⟨hl,hu⟩ := masks_range j y
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le hl),
    add_le_add_left (mul_le_of_le_one_right hp.le hu) _⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.masks_smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.masks_lower
#print axioms Kasumi.Impact.Atlas.Cylinder.masks_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.masks_range
#print axioms Kasumi.Impact.Atlas.Cylinder.global_cap
