import ImpactHullLinear
import ImpactGridBoxFactors

/-! One optional enlargement of each analytically proved box. The bounds actually used by the linear program are checked, including at zero sweeps. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}


structure Probe where
  atom : Atom
  band : Box

def enclose (p : ℕ) (t : ℚ) (a : Atom) : Box :=
  if ht : 0 < t then
    match a with
    | .scan _ => Bracket.point 0
    | .delta d => (GridBox.weights p t d ht).net
    | .slot d i =>
      if i = 6 then (GridBox.weights p t d ht).speed
      else if i = 7 then (GridBox.weights p t d ht).damping else Bracket.point 0
  else Bracket.point 0

theorem encloses (p : ℕ) (ht : 0 < t) (hu : t ≤ 100) (a : Atom) :
    Holds (enclose p t a) (factor t a) := by
  have hz : Holds (Bracket.point 0) 0 := by simp [Holds,Bracket.point]
  rw [enclose,dif_pos ht]
  cases a with
  | scan i => exact hz
  | delta d => exact (GridBox.weights_cover p ht hu d).net
  | slot d i =>
    simp only [factor]
    split
    · exact (GridBox.weights_cover p ht hu d).speed
    split
    · exact (GridBox.weights_cover p ht hu d).damping
    exact hz

def Probe.lower (b : Probe) := row b.atom b.band.lo
def Probe.upper (b : Probe) := row b.atom b.band.hi
def Probe.actual (b : Probe) (T : ℝ) := row b.atom (factor T b.atom)

def Checked (p : ℕ) (t : ℚ) (b : Probe) : Prop := Inside (enclose p t b.atom) b.band

instance (p : ℕ) (t : ℚ) (b : Probe) : Decidable (Checked p t b) := by
  unfold Checked
  infer_instance

theorem endpoint (ht : 0 < t) (hu : t ≤ 100) {b : Probe} (hb : Checked p t b)
    (j : Fin 5) :
    liftV ℝ b.lower j ≤ b.actual t j ∧ b.actual t j ≤ liftV ℝ b.upper j := by
  have he := Bracket.widen (encloses p ht hu b.atom) hb
  rw [Probe.lower,Probe.upper,row_cast,row_cast]
  exact ⟨row_mono b.atom he.1 j,row_mono b.atom he.2 j⟩

theorem ordered (ht : 0 < t) (hu : t ≤ 100) {b : Probe} (hb : Checked p t b)
    (j : Fin 5) : b.lower j ≤ b.upper j :=
  Rat.cast_le (K:=ℝ) |>.mp (le_trans (endpoint ht hu hb j).1 (endpoint ht hu hb j).2)

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.encloses
#print axioms Kasumi.Impact.Port.Hull.endpoint
#print axioms Kasumi.Impact.Port.Hull.ordered
