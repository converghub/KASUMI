import ImpactGridBoxSchedule

/-!
For very large sweep counts the upper endpoint of the direct damping interval can be
zero. Retain the exact power symbolically to certify its sign and relative width
without materializing it.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

structure Factored where
  base : ℚ
  exponent : ℕ
  coefficient : Box
  deriving DecidableEq

def multiplier (p : ℕ) (T : ℚ) (d : Grid) := quotient (secant p T d) (released p T)

def factoredDamping (p : ℕ) (T : ℚ) (d : Grid) : Factored :=
  ⟨retained (step T d),d.j+1,multiplier p T d⟩

/-- Meaning of a signed factored interval. Only expand for short powers. -/
def expanded (a : Factored) : Box :=
  let g := a.base^a.exponent
  ⟨-(g*a.coefficient.hi),-(g*a.coefficient.lo)⟩

theorem multiplier_positive (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    0 < (multiplier p T d).lo :=
  div_pos (secant_positive p ht hu d)
    ((released_pos p ht).trans_le (ordered (released_holds p ht hu)))

theorem multiplier_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    let h := meshStep T d.n
    Holds (multiplier p T d) (divided (Relax.factor h (eps h d.j)) (1/(1+h)) (2*d.n) /
      (1-Real.exp (-2*(T:ℝ)))) :=
  quotient_holds (secant_holds p ht hu d) (released_holds p ht hu)
    (secant_positive p ht hu d).le (released_pos p ht)

theorem factored_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    Holds (expanded (factoredDamping p T d)) (damping (meshStep T d.n) d.n d.j) := by
  rw [damping,elapsed_release,real_drop (cast_pos ht d),neg_div,mul_div_assoc]
  have h := multiplier_holds p ht hu d
  have hm : 0 ≤ Relax.fraction (meshStep T d.n) ^ (d.j+1) :=
    pow_nonneg (Relax.fraction_bounds (cast_pos ht d)).1.le _
  simp only [Holds,expanded,factoredDamping,Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,
    cast_retained,cast_step]
  exact ⟨neg_le_neg (mul_le_mul_of_nonneg_left h.2 hm),
    neg_le_neg (mul_le_mul_of_nonneg_left h.1 hm)⟩

theorem factored_negative (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    (expanded (factoredDamping p T d)).hi < 0 :=
  neg_neg_of_pos (mul_pos (pow_pos (retained_range (step_pos ht d)).1 _)
    (multiplier_positive p ht hu d))

theorem factored_agrees (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) (hj : d.j ≤ 32) :
    expanded (factoredDamping p T d) = attenuation p T d ht := by
  rw [attenuation_formula p ht hu d hj]
  simp only [expanded,factoredDamping,multiplier,quotient,mul_div_assoc]

theorem expanded_control {a : Factored} {ε : ℚ} (ha : 0 ≤ a.base)
    (h : width a.coefficient ≤ ε*a.coefficient.lo) :
    width (expanded a) ≤ ε * -(expanded a).hi := by
  simp only [expanded,width,neg_sub_neg,neg_neg,←mul_sub,mul_left_comm ε (a.base^a.exponent)]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg ha _)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.multiplier_positive
#print axioms Kasumi.Impact.Port.GridBox.multiplier_holds
#print axioms Kasumi.Impact.Port.GridBox.factored_holds
#print axioms Kasumi.Impact.Port.GridBox.factored_negative
#print axioms Kasumi.Impact.Port.GridBox.factored_agrees
#print axioms Kasumi.Impact.Port.GridBox.expanded_control
