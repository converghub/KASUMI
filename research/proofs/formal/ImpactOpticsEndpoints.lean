import ImpactOpticsSegment
import ImpactCylinderRimIdeal

/-! The limiting stencil multiplied by the drag contrast is affine in that contrast. Two exact rational checks therefore suffice even for the nonseparable row. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)


def normalized {K : Type} [Field K] (L : K) : Matrix5 K :=
  ![![L,-L,0,0,0],
    ![0,0,1,-1,0],
    ![-450*L/481,0,(-31*L-257)/481,(-31*L+257)/481,512*L/481],
    ![-512*L/481,0,(512*L-224)/481,(512*L+224)/481,-512*L/481],
    ![L,L,-L,-L,0]]

theorem contrast_bound : contrast ≤ 9/20 := by
  have hl : cutLow ≤ 159/200 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 159/200) h.le 3
    rw [cut_low_cube] at hh
    norm_num at hh
  have hr : cutHigh ≤ 331/200 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 331/200) h.le 3
    rw [cut_high_cube] at hh
    norm_num at hh
  rw [contrast]
  linarith

theorem cast_normalized (v : ℚ) :
    castRows (normalized v) = normalized (v:ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [castRows,normalized]

theorem endpoint_zero : safeRows (normalized (0:ℝ)) 2 := by
  have h : safeRows (normalized (0:ℚ)) 2 := by unfold safeRows; decide +kernel
  simpa only [cast_normalized,Rat.cast_zero,Rat.cast_ofNat] using transfer h

theorem endpoint_high : safeRows (normalized (9/20:ℝ)) 2 := by
  have h : safeRows (normalized (9/20:ℚ)) 2 := by unfold safeRows; decide +kernel
  simpa only [cast_normalized,Rat.cast_div,Rat.cast_ofNat] using transfer h

theorem interior (v : ℝ) :
    normalized v = blend (20*v/9) (normalized 0) (normalized (9/20)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [blend,normalized] <;> ring

theorem guard_normalized : safeRows (normalized contrast) 2 := by
  have h : 20*contrast/9 ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith only [contrast_range.1,contrast_bound]
  rw [interior]
  exact convex h endpoint_zero endpoint_high

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.contrast_bound
#print axioms Kasumi.Impact.Port.Optics.cast_normalized
#print axioms Kasumi.Impact.Port.Optics.endpoint_zero
#print axioms Kasumi.Impact.Port.Optics.endpoint_high
#print axioms Kasumi.Impact.Port.Optics.interior
#print axioms Kasumi.Impact.Port.Optics.guard_normalized
