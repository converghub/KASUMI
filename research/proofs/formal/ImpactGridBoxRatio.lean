import ImpactGridBoxDecrement

/-!
Normalization by the finite-time release. The positive cone admits an exact
two-endpoint formula for the quotient. No extra rounding is required.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def quotient (A B : Box) : Box := ⟨A.lo/B.hi,A.hi/B.lo⟩

theorem quotient_holds {A B : Box} {x y : ℝ}
    (ha : Holds A x) (hb : Holds B y) (hl : 0 ≤ A.lo) (hp : 0 < B.lo) :
    Holds (quotient A B) (x/y) := by
  rw [quotient,←div_ends hl hp (ordered ha) (ordered hb) (Or.inl hp)]
  exact div_holds ha hb _

def implicitGain (p : ℕ) (T : ℚ) (d : Grid) : Box := quotient (implicitLoss p T d) (released p T)
def finiteGain (p : ℕ) (T : ℚ) (d : Grid) : Box := quotient (stoppedLoss p T d) (released p T)

theorem implicitGain_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    Holds (implicitGain p T d) (exactGain (meshStep T d.n) d.n) := by
  rw [exactGain,speed,sub_add_cancel,resolved,one_pow,elapsed_release]
  exact quotient_holds (implicitLoss_holds p ht d) (released_holds p ht hu)
    (implicitLoss_pos p ht d).le (released_pos p ht)

theorem finiteGain_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    Holds (finiteGain p T d) (gain (meshStep T d.n) d.n d.j) := by
  rw [gain,Port.ratio,←sample_update,←sample_release,elapsed_release]
  exact quotient_holds (stoppedLoss_holds p ht d) (released_holds p ht hu)
    (stoppedLoss_nonneg p ht d) (released_pos p ht)

theorem implicitGain_pos (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    0 < (implicitGain p T d).lo :=
  div_pos (implicitLoss_pos p ht d) ((released_pos p ht).trans_le (ordered (released_holds p ht hu)))

theorem finiteGain_pos (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) (hj : 0 < d.j) :
    0 < (finiteGain p T d).lo :=
  div_pos (stoppedLoss_pos p ht d hj) ((released_pos p ht).trans_le (ordered (released_holds p ht hu)))

theorem frozen_gain (p : ℕ) (T : ℚ) (d : Grid) (hj : d.j = 0) :
    finiteGain p T d = point 0 := by
  simp [finiteGain,quotient,stoppedLoss,hj,point]

theorem cutAt_pos (p : ℕ) {h : ℚ} (hh : 0 < h) (hu : h ≤ 100) :
    0 < (cutAt p h hh).lo := by
  have he := ordered (shifted_holds p hh hu)
  have hp := shifted_pos p hh
  rw [cutAt,div_ends (A:=point (2*h)) (by simp [point]; positivity) hp le_rfl he]
  exact lt_of_lt_of_le (div_pos (by positivity : 0 < 2*h) (hp.trans_le he)) (le_max_right _ _)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.quotient_holds
#print axioms Kasumi.Impact.Port.GridBox.implicitGain_holds
#print axioms Kasumi.Impact.Port.GridBox.finiteGain_holds
#print axioms Kasumi.Impact.Port.GridBox.implicitGain_pos
#print axioms Kasumi.Impact.Port.GridBox.finiteGain_pos
#print axioms Kasumi.Impact.Port.GridBox.frozen_gain
#print axioms Kasumi.Impact.Port.GridBox.cutAt_pos
