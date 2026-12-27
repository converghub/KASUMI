import CaseForceIEEEData

/-! Classify every subtraction and both exceptional faces, including the
second nearest value at the exact midpoint. -/
namespace Kasumi.CaseForce.Binary64

theorem contrast_strict (e : Fin 86) :
    StrictRN (difference64 cylinder e) (written64 cylinder e) := by
  by_cases hi : e = 54
  · subst e
    apply nearest_grid (n:=55) (contrast_offset 54).2.2.1
    · use -4691320899755554
      rw [contrast_word]
      norm_num [abs_div]
    · rw [offset_input _ contrast_offset, contrast_word]
      norm_num [abs_div]
    · rw [offset_input _ contrast_offset, contrast_word]
      norm_num [abs_div]
  exact strict_off_index _ contrast_offset e hi

theorem drag_nearest : Nearest (difference64 Drag.cylinder 9) (written64 Drag.cylinder 9) := by
  apply nearest_closed (n:=54) (drag_offset 9).2.2.1
  · use 5485708952184268
    rw [drag_word]
    norm_num [abs_div]
  · rw [offset_input _ drag_offset, drag_word]
    norm_num [abs_div]
  · rw [offset_input _ drag_offset, drag_word]
    norm_num [abs_div]

theorem drag_tie :
    Tie (difference64 Drag.cylinder 9) (written64 Drag.cylinder 9)
      (5485708952184267 / 2^54) := by
  apply midpoint_tie drag_nearest
  · refine ⟨5485708952184267,-54,?_⟩
    norm_num [abs_div]
  · refine ⟨5485708952184268,-54,?_⟩
    rw [drag_word]
    norm_num [Int.even_iff]
  · intro he
    obtain ⟨m,hm,hme⟩ := grid_even (n:=54) he (by norm_num [abs_div])
    have eq : (5485708952184267:ℤ) = m := by
      apply (Int.cast_inj (α:=ℝ)).mp
      norm_num at hm ⊢
      exact hm
    rw [← eq, Int.even_iff] at hme
    norm_num at hme
  · rw [offset_input _ drag_offset, drag_word]
    norm_num [abs_div]

theorem drag_rounded (e : Fin 45) :
    RoundEven (difference64 Drag.cylinder e) (written64 Drag.cylinder e) := by
  by_cases hi : e = 9
  · subst e
    exact tie_even drag_tie
  exact strict_nearest (strict_off_index _ drag_offset e hi)

theorem drag_unique_tie (e : Fin 45) :
    (∃ z, Nearest (difference64 Drag.cylinder e) z ∧ z ≠ written64 Drag.cylinder e) ↔
    e = 9 := by
  constructor
  · rintro ⟨z,hz,hne⟩
    by_contra hi
    have h := strict_off_index _ drag_offset e hi
    exact (not_lt.mpr (hz.2 _ h.1)) (h.2 _ hz.1 hne)
  · intro hi
    subst e
    exact ⟨_, (drag_tie.2.1 _).mpr (.inr rfl), drag_tie.1⟩

end Kasumi.CaseForce.Binary64

#print axioms Kasumi.CaseForce.Binary64.contrast_strict
#print axioms Kasumi.CaseForce.Binary64.drag_nearest
#print axioms Kasumi.CaseForce.Binary64.drag_tie
#print axioms Kasumi.CaseForce.Binary64.drag_rounded
#print axioms Kasumi.CaseForce.Binary64.drag_unique_tie
