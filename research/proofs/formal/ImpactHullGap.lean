import ImpactHullFloor

/-! An observable upper bound and a necessary lower bound on the best radius. The endpoints of the inner problem need not themselves belong to a physical experiment. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


structure Pin where
  left : QHeat
  right : QHeat

def Pinned (F : Frame n) (d : Pin) := Closed F d.left ∧ Closed F d.right

def ceilingLeft (b : Probe) (d : Pin) := pair b.upper d.left
def floorRight (b : Probe) (d : Pin) := pair b.lower d.right
def unavoidable (b : Probe) (d : Pin) := max 0 ((floorRight b d-ceilingLeft b d)/2)

variable {d : Pin} {s : Rate n}

theorem compulsory (h : Ready F) (hb : Checked F.p F.t b)
    (hp : Interior F u) (hd : Pinned F d) (hh : Safe F b.atom c R) :
    c-↑(ceilingLeft b d) ≤ R ∧ ↑(floorRight b d)-c ≤ R ∧ ↑(unavoidable b d) ≤ R := by
  have hn := (abs_nonneg _).trans (hh _ (permitted h hp).1 (permitted h hp).2)
  have hl : c-R ≤ ↑(ceilingLeft b d) := (floor_bounds h hb hp hd.1 hh).1
  have hr : ↑(floorRight b d) ≤ c+R := (floor_bounds h hb hp hd.2 hh).2
  refine ⟨by linarith only [hl],by linarith only [hr],?_⟩
  rw [unavoidable,Rat.cast_max,Rat.cast_zero,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat]
  exact max_le hn (by linarith only [hl,hr])

def Best (F : Frame n) (a : Atom) (R : ℝ) :=
  (∃ c, Safe F a c R) ∧ ∀ c' R', Safe F a c' R' → R ≤ R'

theorem gap (h : Ready F) (hp : Interior F u)
    (hs : Priced F b s) (hd : Pinned F d) :
    Safe F b.atom (midpoint F s) (spread F s) ∧
    (∀ c R, Safe F b.atom c R → ↑(unavoidable b d) ≤ R) ∧
    unavoidable b d ≤ spread F s := by
  have he := price h (interior_feasible h hp) hs
  exact ⟨he,fun _ _ hg => (compulsory h hs.1 hp hd hg).2.2,
    (Rat.cast_le (K:=ℝ)).mp (compulsory h hs.1 hp hd he).2.2⟩

theorem sharp (h : Ready F) (hp : Interior F u)
    (hs : Priced F b s) (hd : Pinned F d) (he : spread F s = unavoidable b d) :
    Best F b.atom (spread F s) := by
  obtain ⟨hc,hr,_⟩ := gap h hp hs hd
  exact ⟨⟨_,hc⟩,he.symm ▸ hr⟩

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.compulsory
#print axioms Kasumi.Impact.Port.Hull.gap
#print axioms Kasumi.Impact.Port.Hull.sharp
