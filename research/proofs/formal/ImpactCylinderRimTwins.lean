import ImpactCylinderRimMatched

/-! The first matched lens varies only in the lower layer. The second
adds the upper mask. Their difference isolates the solid after the known
drag contribution has been removed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


variable {p w η : ℝ}

def twinMask (w η y : ℝ) := lowerMask w y + η*upperMask w y

theorem twin_range (hw : 1 ≤ w) (he : η ∈ Icc (0:ℝ) 1) (y : ℝ) :
    twinMask w η y ∈ Icc (0:ℝ) 1 := by
  unfold twinMask
  rcases le_total y 1 with h|h
  · rw [upper_off hw h,mul_zero,add_zero]
    exact rise_range _
  rw [lower_off hw h,zero_add]
  have hr : upperMask w y ∈ Icc (0:ℝ) 1 := rise_range _
  exact ⟨mul_nonneg he.1 hr.1,mul_le_one₀ he.2 hr.1 hr.2⟩

def twinLens (p w η : ℝ) (hp : 0 < p) (hw : 1 ≤ w) (he : η ∈ Icc (0:ℝ) 1) : Lens where
  span := fun y => 1 + p*twinMask w η y
  smooth := contDiff_const.add (contDiff_const.mul ((lower_smooth w).add
    (contDiff_const.mul (upper_smooth w))))
  positive := fun y => add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp.le (twin_range hw he y).1)

variable (hp : 0 < p) (hw : 1 ≤ w) (he : η ∈ Icc (0:ℝ) 1)

theorem twin_cap (y : ℝ) :
    (twinLens p w η hp hw he).span y ∈ Icc (1:ℝ) (1+p) := by
  obtain ⟨hl,hu⟩ := twin_range hw he y
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le hl),
    add_le_add_left (mul_le_of_le_one_right hp.le hu) _⟩

theorem twin_lower (n : ℕ) :
    (∫ y in (0:ℝ)..1, (twinLens p w η hp hw he).span y * y^n) =
      (∫ y in (0:ℝ)..1, y^n) + p * (∫ y in (0:ℝ)..1, lowerMask w y * y^n) := by
  have h : Continuous fun y : ℝ => y^n := continuous_id.pow _
  have hc : Continuous fun y => p * (lowerMask w y * y^n) :=
    continuous_const.mul ((lower_smooth w).continuous.mul h)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  simp [twinLens,twinMask,upper_off hw hy.2,add_mul,mul_assoc]

theorem twin_upper (n : ℕ) :
    (∫ y in (1:ℝ)..2, (twinLens p w η hp hw he).span y * y^n) =
      (∫ y in (1:ℝ)..2, y^n) + (p*η) * (∫ y in (1:ℝ)..2, upperMask w y * y^n) := by
  have h : Continuous fun y : ℝ => y^n := continuous_id.pow _
  have hc : Continuous fun y => (p*η) * (upperMask w y * y^n) :=
    continuous_const.mul ((upper_smooth w).continuous.mul h)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hy
  simp [twinLens,twinMask,lower_off hw hy.1,add_mul,mul_assoc]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.twin_range
#print axioms Kasumi.Impact.Atlas.Cylinder.twin_cap
#print axioms Kasumi.Impact.Atlas.Cylinder.twin_lower
#print axioms Kasumi.Impact.Atlas.Cylinder.twin_upper
