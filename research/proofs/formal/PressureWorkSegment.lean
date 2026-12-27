import PressureWorkNorms

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

def parabola (U V C b : ℝ) := (1-b)*U+b*V-b*(1-b)*C
def slope (U V C b : ℝ) := 2*C*b-(U+C-V)
def clip (b : ℝ) := max 0 (min 1 b)
def best (U V C : ℝ) := if 0 < C then clip ((U+C-V)/(2*C)) else if V<U then 1 else 0

variable (U V C x y : ℝ)

theorem ends : parabola U V C 0=U ∧ parabola U V C 1=V := by simp [parabola]
theorem change :
    parabola U V C y-parabola U V C x=(y-x)*slope U V C x + C*(y-x)^2 := by
  unfold parabola slope
  ring

theorem clip_mem : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left ..)⟩

theorem best_mem : best U V C ∈ Set.Icc (0:ℝ) 1 := by
  unfold best
  split_ifs
  · exact clip_mem _
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem optimality (hy : y ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ C) :
    0 ≤ (y-best U V C)*slope U V C (best U V C) := by
  rcases hc.eq_or_lt with h₀|h₀
  · rw [←h₀,best,if_neg (lt_irrefl _),slope]
    split_ifs with hh
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.2) (by linarith)
    exact mul_nonneg (by simpa using hy.1) (by linarith)
  have hp : 0 < 2*C := by positivity
  let z := (U+C-V)/(2*C)
  have hz : z*(2*C) = U+C-V := div_mul_cancel₀ _ hp.ne'
  rw [best,if_pos h₀,slope]
  change 0 ≤ (y-clip z)*(2*C*clip z - (U+C-V))
  rcases le_or_gt z 0 with h|h
  · rw [clip,max_eq_left ((min_le_right ..).trans h)]
    exact mul_nonneg (by simpa using hy.1)
      (by linarith only [hz,mul_nonpos_of_nonpos_of_nonneg h hp.le])
  rcases le_or_gt z 1 with h'|h'
  · rw [clip,min_eq_right h',max_eq_right h.le,mul_comm (2*C),hz,sub_self,mul_zero]
  rw [clip,min_eq_left h'.le,max_eq_right zero_le_one]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.2)
    (by linarith only [hz,mul_le_mul_of_nonneg_right h'.le hp.le])

theorem strong_min (hy : y ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ C) :
    parabola U V C (best U V C) + C*(y-best U V C)^2 ≤ parabola U V C y := by
  linarith only [optimality U V C y hy hc,change U V C (best U V C) y]

theorem minimal (hy : y ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ C) :
    parabola U V C (best U V C) ≤ parabola U V C y :=
  (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _))).trans (strong_min U V C y hy hc)

theorem dominates (hc : 0 ≤ C) : parabola U V C (best U V C) ≤ min U V :=
  le_min ((minimal U V C 0 ⟨le_rfl,zero_le_one⟩ hc).trans_eq (ends ..).1)
    ((minimal U V C 1 ⟨zero_le_one,le_rfl⟩ hc).trans_eq (ends ..).2)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.ends
#print axioms Kasumi.PressureWork.change
#print axioms Kasumi.PressureWork.clip_mem
#print axioms Kasumi.PressureWork.best_mem
#print axioms Kasumi.PressureWork.optimality
#print axioms Kasumi.PressureWork.strong_min
#print axioms Kasumi.PressureWork.minimal
#print axioms Kasumi.PressureWork.dominates
