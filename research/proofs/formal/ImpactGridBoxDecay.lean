import ImpactBracketPrecision
import ImpactPortPair

/-!
First enclose the two exponential differences. Analytic one-sided barriers keep both
denominators away from zero at every working precision and every positive rational
duration.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

def restrict (a b : ℚ) (A : Box) : Box := ⟨max a A.lo,min b A.hi⟩
def released (p : ℕ) (t : ℚ) : Box :=
  restrict (2*t/(1+2*t)) (min 1 (2*t)) (sub (point 1) (expAt p (-2*t)))

def shifted (p : ℕ) (h : ℚ) : Box :=
  let e := sub (expAt p (2*h)) (point 1)
  ⟨max (2*h*(1+h)) e.lo, e.hi⟩

variable {x t : ℝ} {p : ℕ} {T h : ℚ} {A : Box}

theorem restrict_holds (hA : Holds A x) {a b : ℚ}
    (hl : (a:ℝ) ≤ x) (hu : x ≤ b) : Holds (restrict a b A) x := by
  rw [Holds,restrict,Rat.cast_max,Rat.cast_min]
  exact ⟨max_le hl hA.1,le_min hu hA.2⟩

theorem one_holds : Holds (point 1) 1 := by simpa using point_holds 1

theorem exp_arg (ht : 0 < T) (hu : T ≤ 100) : |2*T| ≤ 200 := by
  rw [abs_of_pos (by positivity)]
  linarith

theorem decay_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) :
    Holds (expAt p (-2*T)) (Real.exp (-2*(T:ℝ))) := by
  have h : |-2*T| ≤ 200 := by rw [neg_mul,abs_neg]; exact exp_arg ht hu
  simpa only [Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat] using expAt_holds p h

theorem loss_bounds (ht : 0 < t) :
    2*t/(1+2*t) ≤ 1-Real.exp (-2*t) ∧ 1-Real.exp (-2*t) ≤ min 1 (2*t) := by
  constructor
  · have ha : 1+2*t ≤ Real.exp (2*t) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have hb : 0 < 1+2*t := by positivity
    have hi := inv_anti₀ hb ha
    rw [neg_mul,Real.exp_neg,le_sub_comm]
    refine hi.trans ?_
    rw [←one_div,le_sub_iff_add_le,←add_div,div_self hb.ne']
  · exact le_min (sub_le_self _ (Real.exp_pos _).le)
      (by linarith only [Real.add_one_le_exp (-2*t)])

theorem released_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) :
    Holds (released p T) (1-Real.exp (-2*(T:ℝ))) := by
  have h := loss_bounds (Rat.cast_pos.mpr ht : (0:ℝ) < T)
  refine restrict_holds (sub_holds one_holds (decay_holds p ht hu)) ?_ ?_
  · simpa using h.1
  simpa using h.2

theorem released_pos (p : ℕ) (ht : 0 < T) : 0 < (released p T).lo :=
  lt_of_lt_of_le (by positivity : 0 < 2*T/(1+2*T)) (le_max_left _ _)

theorem shifted_holds (p : ℕ) (hh : 0 < h) (hu : h ≤ 100) :
    Holds (shifted p h) (Real.exp (2*(h:ℝ))-1) := by
  have he : Holds (expAt p (2*h)) (Real.exp (2*(h:ℝ))) := by
    simpa only [Rat.cast_mul,Rat.cast_ofNat] using expAt_holds p (exp_arg hh hu)
  have h₁ := sub_holds he one_holds
  refine ⟨?_,h₁.2⟩
  simp only [shifted,Rat.cast_max]
  refine max_le ?_ h₁.1
  push_cast
  linarith only [quadratic_exp (Rat.cast_pos.mpr hh)]

theorem shifted_pos (p : ℕ) (hh : 0 < h) : 0 < (shifted p h).lo :=
  lt_of_lt_of_le (by positivity : 0 < 2*h*(1+h)) (le_max_left _ _)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.restrict_holds
#print axioms Kasumi.Impact.Port.GridBox.one_holds
#print axioms Kasumi.Impact.Port.GridBox.exp_arg
#print axioms Kasumi.Impact.Port.GridBox.decay_holds
#print axioms Kasumi.Impact.Port.GridBox.loss_bounds
#print axioms Kasumi.Impact.Port.GridBox.released_holds
#print axioms Kasumi.Impact.Port.GridBox.released_pos
#print axioms Kasumi.Impact.Port.GridBox.shifted_holds
#print axioms Kasumi.Impact.Port.GridBox.shifted_pos
