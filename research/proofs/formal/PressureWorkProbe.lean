import PressureWorkScalar

/-! A rational test for the global lower envelope of the flux bound. Failure supplies a witness. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

def Feasible (U V C H : ℝ) := 0 ≤ H ∧ ∀ b ∈ Set.Icc (0:ℝ) 1, 0 ≤ parabola U V C b
def cut (H T : ℝ) := if 0 < H then max 0 (1-T/H) else 0
def probe (U V C H T : ℝ) := optQuad U V C H T (cut H T)
def verdict (U V C H T : ℝ) := quad U V C H T (probe U V C H T)

variable {U V C H T b : ℝ} (ok : Feasible U V C H) (hT : 0 ≤ T)

include hT
theorem cut_mem (H : ℝ) : cut H T ∈ Set.Icc (0:ℝ) 1 := by
  rw [cut]
  split_ifs with h
  · exact ⟨le_max_left ..,max_le zero_le_one
      (sub_le_self _ (div_nonneg hT h.le))⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem cut_le (hH : 0 ≤ H) (hb : 0 ≤ b) : cut H T ≤ b ↔ (1-b)*H ≤ T := by
  rcases hH.eq_or_lt with he|hp
  · simp [cut,←he,hb,hT]
  rw [cut,if_pos hp,max_le_iff,and_iff_right hb,sub_le_comm,le_div_iff₀ hp]

theorem probe_mem (U V C H : ℝ) : probe U V C H T ∈ Set.Icc (0:ℝ) 1 := by
  have he : probe U V C H T ∈ Set.Icc (cut H T) 1 :=
    map_unit _ _ (cut_mem hT H) (best_mem ..)
  exact ⟨(cut_mem hT H).1.trans he.1,he.2⟩

include ok
theorem probe_test :
    0 ≤ verdict U V C H T ↔ T ≤ shape U V C H (probe U V C H T) := by
  let z := probe U V C H T
  have hx : z ∈ Set.Icc (0:ℝ) 1 := probe_mem hT _ _ _ _
  have hz : (1-z)*H ≤ T := (cut_le hT ok.1 hx.1).mp
    (map_unit _ _ (cut_mem hT H) (best_mem ..)).1
  have he := Real.sq_sqrt (ok.2 z hx)
  rw [verdict,quad,shape]
  change 0 ≤ parabola U V C z - _ ↔ T ≤ (1-z)*H+_
  constructor
  · intro hh
    nlinarith only [hh,he,Real.sqrt_nonneg (parabola U V C z)]
  intro hh
  nlinarith only [he,pow_le_pow_left₀ (sub_nonneg.mpr hz)
    (show T-(1-z)*H ≤ Real.sqrt (parabola U V C z) by linarith only [hh]) 2]

theorem rational_test :
    0 ≤ verdict U V C H T ↔ ∀ z ∈ Set.Icc (0:ℝ) 1, T ≤ shape U V C H z := by
  constructor
  · intro hh z hz
    rw [shape]
    rcases le_or_gt ((1-z)*H) T with h|h
    · have hq : 0 ≤ quad U V C H T z :=
        hh.trans (quad_min _ _ _ _ _ _ _ (cut_mem hT H)
          ⟨(cut_le hT ok.1 hz.1).mpr h,hz.2⟩)
      rw [quad] at hq
      nlinarith only [hq,Real.sq_sqrt (ok.2 z hz),Real.sqrt_nonneg (parabola U V C z)]
    exact h.le.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  intro hh
  exact (probe_test ok hT).mpr (hh _ (probe_mem hT _ _ _ _))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.cut_mem
#print axioms Kasumi.PressureWork.cut_le
#print axioms Kasumi.PressureWork.probe_mem
#print axioms Kasumi.PressureWork.probe_test
#print axioms Kasumi.PressureWork.rational_test
