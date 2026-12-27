import PressureWorkSegment

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

variable (U V C : ℝ)

theorem strict_dominance (hc : 0 ≤ C) :
    parabola U V C (best U V C) < min U V ↔ |U-V| < C := by
  have ha := ends U V C
  constructor
  · intro hs
    by_contra hh
    by_cases hp : 0 < C
    · have hpos : 0 < 2*C := by positivity
      rw [best,if_pos hp,clip] at hs
      rw [not_lt,le_abs] at hh
      rcases hh with h|h
      · rw [min_eq_left ((le_div_iff₀ hpos).mpr (by linarith)),
          max_eq_right zero_le_one,ha.2] at hs
        exact (not_lt.mpr (min_le_right ..)) hs
      rw [max_eq_left ((min_le_right ..).trans ((div_nonpos_of_nonpos_of_nonneg
        (by linarith) hpos.le))),ha.1] at hs
      exact (not_lt.mpr (min_le_left ..)) hs
    rw [best,if_neg hp] at hs
    split_ifs at hs
    · rw [ha.2] at hs
      exact (not_lt.mpr (min_le_right ..)) hs
    rw [ha.1] at hs
    exact (not_lt.mpr (min_le_left ..)) hs
  intro hs
  have hp : 0 < C := (abs_nonneg _).trans_lt hs
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have hpos : 0 < 2*C := by positivity
  have hb : 0 < best U V C ∧ best U V C < 1 := by
    have h₁ : 0 < (U+C-V)/(2*C) := div_pos (by linarith) hpos
    have h₂ : (U+C-V)/(2*C) < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
    rw [best,if_pos hp,clip,min_eq_right h₂.le,max_eq_right h₁.le]
    exact ⟨h₁,h₂⟩
  apply lt_min
  · have h := strong_min U V C 0 ⟨le_rfl,zero_le_one⟩ hc
    rw [ha.1] at h
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hp (sq_pos_of_ne_zero
      (sub_ne_zero.mpr hb.1.ne)))) h
  have h := strong_min U V C 1 ⟨zero_le_one,le_rfl⟩ hc
  rw [ha.2] at h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hp (sq_pos_of_ne_zero
    (sub_ne_zero.mpr hb.2.ne')))) h

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.strict_dominance
