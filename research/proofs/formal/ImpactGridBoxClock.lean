import ImpactGridBoxDecay

/-!
Right-endpoint quadrature. In addition to the computed exponential, the returned
interval uses a quadratic-width analytic estimate in the short-step regime.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

variable {t : ℝ} {T h : ℚ} {p : ℕ}

def cutAt (p : ℕ) (h : ℚ) (hh : 0 < h) : Box :=
  let d := shifted p h
  let c := Bracket.div (point (2*h)) d (Or.inl (shifted_pos p hh))
  restrict (1-h) (1/(1+h)) c

theorem cut_upper (ht : 0 < t) : cut t ≤ 1/(1+t) := by
  have ha : 0 < Real.exp (2*t)-1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity))
  rw [cut,div_le_div_iff₀ ha (by positivity)]
  linarith only [quadratic_exp ht]

theorem cutAt_holds (p : ℕ) (hh : 0 < h) (hu : h ≤ 100) :
    Holds (cutAt p h hh) (cut h) := by
  have ht : (0:ℝ) < h := Rat.cast_pos.mpr hh
  refine restrict_holds ?_ ?_ ?_
  · have he : Holds (point (2*h)) (2*(h:ℝ)) := by simpa using point_holds (2*h)
    exact div_holds he (shifted_holds p hh hu) _
  · simpa using rectangle ht
  simpa using cut_upper ht

theorem restrict_width (a b : ℚ) (A : Box) : width (restrict a b A) ≤ b-a :=
  sub_le_sub (min_le_left _ _) (le_max_left _ _)

theorem cutAt_width (p : ℕ) (hh : 0 < h) : width (cutAt p h hh) ≤ h^2/(1+h) := by
  refine (restrict_width _ _ _).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem released_width (p : ℕ) (ht : 0 < T) : width (released p T) ≤ 4*T^2/(1+2*T) := by
  refine (restrict_width _ _ _).trans ?_
  refine (sub_le_sub (min_le_right _ _) le_rfl).trans (le_of_eq ?_)
  field_simp
  ring

theorem release_witness (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) :
    0 < (released p T).lo ∧ (released p T).hi ≤ 1 ∧
    (released p T).lo ≤ (released p T).hi :=
  ⟨released_pos p ht, (min_le_left _ _).trans (min_le_left _ _),
    Rat.cast_le.mp ((released_holds p ht hu).1.trans (released_holds p ht hu).2)⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.cut_upper
#print axioms Kasumi.Impact.Port.GridBox.cutAt_holds
#print axioms Kasumi.Impact.Port.GridBox.restrict_width
#print axioms Kasumi.Impact.Port.GridBox.cutAt_width
#print axioms Kasumi.Impact.Port.GridBox.released_width
#print axioms Kasumi.Impact.Port.GridBox.release_witness
