import ImpactHullAdvice
import ImpactHullNoisy

/-! For this three-row archive the guaranteed reduction exceeds 114 even after export rounding. The baseline protects the decoder on the entire raw cube, with no sign or shear restrictions. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


open Casee73b3f34fb12b9da2f86

def lowerTime : ℚ := 3490602183750752/10^20
def upperTime : ℚ := 3490602183750757/10^20

theorem tiny_gap : 0 < lowerTime ∧ upperTime-lowerTime = 5/10^20 := by decide +kernel

theorem time_bound (m : Setting) (hm : Allowed m) :
    Found Casee73b3f34fb12b9da2f86.data m ∧ (∀ c R, Physical Casee73b3f34fb12b9da2f86.data m probe6.atom c R → ↑lowerTime ≤ R) ∧
    ∀ c, Holds saved6.center c → Physical Casee73b3f34fb12b9da2f86.data m probe6.atom c ↑upperTime := by
  have hc : Certified Casee73b3f34fb12b9da2f86.data probe6.atom lo6 hi6 lowerTime saved6 :=
    publish ready admissible match_time print_time (by decide +kernel)
  exact numerical hc (by decide +kernel) m hm

theorem comparison {c R : ℝ} (hc : Cube (meshStep (Casee73b3f34fb12b9da2f86.data.t:ℝ) 8) 8 2
    (liftV ℝ Casee73b3f34fb12b9da2f86.data.y) (1/1000) c R) : 114 * (upperTime:ℝ) < R := by
  have hh : 0 < meshStep (Casee73b3f34fb12b9da2f86.data.t:ℝ) 8 := div_pos (Rat.cast_pos.mpr ready.1) (by norm_num)
  have hl := raw_lower hh (by decide) (by decide) (by norm_num) hc
  have hu : (114:ℝ) * upperTime < 4 * (1/1000) := by norm_num [upperTime]
  exact hu.trans_le ((le_add_of_nonneg_right (abs_nonneg _)).trans hl)

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.tiny_gap
#print axioms Kasumi.Impact.Port.Hull.time_bound
#print axioms Kasumi.Impact.Port.Hull.comparison
