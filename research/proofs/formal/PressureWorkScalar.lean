import PressureWorkFluxBounds

/-! Restriction of a signed quadratic to any subinterval ending at one. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

variable (U V C H T x y : ℝ)

theorem any_minimum (hy : y ∈ Set.Icc (0:ℝ) 1) :
    parabola U V C (best U V C) ≤ parabola U V C y := by
  rcases le_or_gt 0 C with h|h
  · exact minimal _ _ _ _ hy h
  have hc : y*(1-y)*C ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)) h.le
  rw [best,if_neg (not_lt.mpr h.le)]
  split_ifs with hh
  · rw [(ends ..).2,parabola]
    linarith only [hc,mul_le_mul_of_nonneg_left hh.le (sub_nonneg.mpr hy.2)]
  rw [(ends ..).1,parabola]
  linarith only [hc,mul_le_mul_of_nonneg_left (le_of_not_gt hh) hy.1]

def rescale (l r : ℝ) := l+(1-l)*r
def quad (U V C H T b : ℝ) := parabola U V C b - (T-(1-b)*H)^2

theorem map_unit (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    rescale x y ∈ Set.Icc x 1 := by
  have h := sub_nonneg.mpr hx.2
  exact ⟨le_add_of_nonneg_right (mul_nonneg h hy.1),by
    unfold rescale
    linarith only [mul_le_mul_of_nonneg_left hy.2 h]⟩

theorem unit_onto (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc x 1) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, rescale x z=y := by
  rcases hx.2.eq_or_lt with hh|hh
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [rescale,le_antisymm hy.1 (hy.2.trans_eq hh.symm)]⟩
  have h := sub_pos.mpr hh
  refine ⟨(y-x)/(1-x),⟨div_nonneg (sub_nonneg.mpr hy.1) h.le,
    (div_le_one h).mpr (by linarith only [hy.2])⟩,?_⟩
  rw [rescale,mul_div_cancel₀ _ h.ne']; ring

theorem quad_recenter :
    quad U V C H T (rescale x y) = parabola (quad U V C H T x) (quad U V C H T 1)
      ((C-H^2)*(1-x)^2) y := by
  unfold quad parabola rescale
  ring

def optQuad (U V C H T l : ℝ) :=
  rescale l (best (quad U V C H T l) (quad U V C H T 1) ((C-H^2)*(1-l)^2))

theorem quad_min (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc x 1) :
    quad U V C H T (optQuad U V C H T x) ≤ quad U V C H T y := by
  obtain ⟨z,hz,rfl⟩ := unit_onto x y hx hy
  rw [optQuad,quad_recenter,quad_recenter]
  exact any_minimum _ _ _ _ hz

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.any_minimum
#print axioms Kasumi.PressureWork.map_unit
#print axioms Kasumi.PressureWork.unit_onto
#print axioms Kasumi.PressureWork.quad_recenter
#print axioms Kasumi.PressureWork.quad_min
