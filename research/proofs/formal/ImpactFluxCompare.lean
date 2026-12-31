import ImpactFluxScore

/-! Sign tests on exact integer scores. The measured quantity can be negative. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set

variable {α w t q : ℚ} {n : ℕ}


variable {p : Packet} {v : ℝ}

theorem lower_iff (h : Represents p v) : 0 ≤ score p q ↔ (q:ℝ) ≤ v := by
  obtain ⟨c,hc,he⟩ := h q
  rw [← Int.cast_nonneg (R := ℝ),he,mul_nonneg_iff_of_pos_left hc,sub_nonneg]

theorem upper_iff (h : Represents p v) : score p q ≤ 0 ↔ v ≤ (q:ℝ) := by
  obtain ⟨c,hc,he⟩ := h q
  rw [← Int.cast_nonpos (R := ℝ),he,← not_lt,mul_pos_iff_of_pos_left hc,sub_pos,not_lt]

theorem lower_lt_iff (h : Represents p v) : 0 < score p q ↔ (q:ℝ) < v := by
  rw [← not_le,upper_iff h,not_le]

theorem upper_lt_iff (h : Represents p v) : score p q < 0 ↔ v < (q:ℝ) := by
  rw [← not_le,lower_iff h,not_le]

theorem passes (ha : α ∈ Ioo (0:ℚ) 1) (hw : w ∈ Ioo (0:ℚ) 1) {l r : ℚ}
    (hl : 0 ≤ score (lo α w n) l) (hr : score (hi α w n) r ≤ 0) :
    value α w ∈ Icc (l:ℝ) (r:ℝ) := by
  have hs := score_pair ha hw n
  have he := certified (cast_unit ha) n (cast_unit hw)
  exact ⟨((lower_iff hs.1).mp hl).trans he.1,he.2.trans ((upper_iff hs.2).mp hr)⟩

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.lower_iff
#print axioms Kasumi.Impact.CubicFlux.Certificate.upper_iff
#print axioms Kasumi.Impact.CubicFlux.Certificate.lower_lt_iff
#print axioms Kasumi.Impact.CubicFlux.Certificate.upper_lt_iff
#print axioms Kasumi.Impact.CubicFlux.Certificate.passes
