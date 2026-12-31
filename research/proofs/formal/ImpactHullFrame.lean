import ImpactHullBand

/-! A single observation table with any finite number of readings. One common duration and one latent heat vector couple every row. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}


structure Frame (n : ℕ) where
  t : ℚ
  p : ℕ
  sample : Fin n → Probe
  y : Fin n → ℚ
  r : Fin n → ℚ

variable {F : Frame n}

def Frame.lo (F : Frame n) (j : Fin 5) (i : Fin n) := (F.sample i).lower j
def Frame.hi (F : Frame n) (j : Fin 5) (i : Fin n) := (F.sample i).upper j
def Frame.map (F : Frame n) (j : Fin 5) (i : Fin n) := (F.sample i).actual F.t j

def Ready (F : Frame n) :=
  0 < F.t ∧ F.t ≤ 100 ∧ (∀ i, 0 ≤ F.r i) ∧ ∀ i, Checked F.p F.t (F.sample i)

def Measured (F : Frame n) (x : Heat) :=
  ∀ i, |value F.t x (F.sample i).atom-(F.y i:ℝ)| ≤ F.r i

def Compatible (F : Frame n) := ∃ x, Admissible x ∧ Measured F x

namespace Ready

theorem ordered (h : Ready F) (j : Fin 5) (i : Fin n) : F.lo j i ≤ F.hi j i :=
  Hull.ordered h.1 h.2.1 (h.2.2.2 i) j

theorem inside (h : Ready F) : Between (liftM ℝ F.lo) (liftM ℝ F.hi) F.map :=
  fun j i => endpoint h.1 h.2.1 (h.2.2.2 i) j

end Ready

theorem measured_iff :
    Measured F x ↔ Observes F.map (liftV ℝ F.y) (liftV ℝ F.r) (encode x) := by
  refine forall_congr' fun i => ?_
  have h : act Finset.univ F.map (encode x) i = value F.t x (F.sample i).atom := by
    rw [←linear]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h]
  rfl

theorem necessary (h : Ready F) (hx : Admissible x) (hy : Measured F x) :
    Within (liftM ℝ F.lo) (liftM ℝ F.hi) (liftV ℝ F.y) (liftV ℝ F.r) (encode x) :=
  (sandwich h.inside (chart.mpr hx)).2 (measured_iff.mp hy)

theorem sufficient (h : Ready F) (hz : Cone.Pattern (liftV ℝ strict) z)
    (hy : Within (liftM ℝ F.hi) (liftM ℝ F.lo) (liftV ℝ F.y) (liftV ℝ F.r) z) :
    Measured F (decode z) := by
  rw [measured_iff,encode_decode]
  exact (sandwich h.inside hz).1 hy

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.Ready.ordered
#print axioms Kasumi.Impact.Port.Hull.Ready.inside
#print axioms Kasumi.Impact.Port.Hull.measured_iff
#print axioms Kasumi.Impact.Port.Hull.necessary
#print axioms Kasumi.Impact.Port.Hull.sufficient
