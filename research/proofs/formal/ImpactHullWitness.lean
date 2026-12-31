import ImpactHullFrame

/-! Explicit rational evidence. A strict point in the narrower region validates actual observations. A signed combination can rule out every latent heat vector. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

abbrev QHeat := Fin 5 → ℚ
variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


def Feasible (F : Frame n) (u : QHeat) :=
  Pattern strict u ∧ Within F.lo F.hi F.y F.r u

def Interior (F : Frame n) (u : QHeat) :=
  Pattern strict u ∧ Within F.hi F.lo F.y F.r u

def Closed (F : Frame n) (u : QHeat) :=
  (∀ j, 0 ≤ u j) ∧ Within F.hi F.lo F.y F.r u

def Reject (F : Frame n) (w : Fin n → ℚ) :=
  Signed F.lo F.hi F.y F.r strict w

theorem outer (h : Ready F) (hy : Compatible F) : Outer F.lo F.hi F.y F.r strict := by
  obtain ⟨x,hx,hz⟩ := hy
  exact (cast_outer (K:=ℝ) strict_nonnegative).mp (outer_iff.mpr
    ⟨_,chart.mpr hx,necessary h hx hz⟩)

theorem exclusion (h : Ready F) (hw : Reject F w) : ¬ Compatible F := by
  intro hy
  exact (signed_iff h.ordered h.2.2.1 strict_nonnegative).mpr ⟨_,hw⟩ (outer h hy)

theorem permitted (h : Ready F) (hp : Interior F u) :
    Admissible (decode (liftV ℝ u)) ∧ Measured F (decode (liftV ℝ u)) :=
  ⟨charts.mpr (cast_pattern.mpr hp.1),
    sufficient h (cast_pattern.mpr hp.1) (cast_within.mpr hp.2)⟩

theorem compatible (h : Ready F) (hp : Interior F u) : Compatible F :=
  ⟨_,permitted h hp⟩

theorem interior_feasible (h : Ready F) (hp : Interior F u) : Feasible F u := by
  obtain ⟨ha,hb⟩ := permitted h hp
  have hc := necessary h ha hb
  rw [encode_decode] at hc
  exact ⟨hp.1,cast_within.mp hc⟩

theorem reject_iff (h : Ready F) :
    (∃ w, Reject F w) ↔ ¬ ∃ u, Feasible F u := by
  rw [←show Outer F.lo F.hi F.y F.r strict ↔ ∃ u, Feasible F u from outer_iff]
  exact (signed_iff h.ordered h.2.2.1 strict_nonnegative).symm

theorem compatible_exact (h : Ready F) (he : F.lo = F.hi) :
    Compatible F ↔ ∃ u, Interior F u := by
  constructor
  · intro hy
    have hh := outer h hy
    rw [he,outer_iff] at hh
    unfold Interior
    rwa [he]
  rintro ⟨v,hv⟩
  exact compatible h hv

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.outer
#print axioms Kasumi.Impact.Port.Hull.exclusion
#print axioms Kasumi.Impact.Port.Hull.permitted
#print axioms Kasumi.Impact.Port.Hull.compatible
#print axioms Kasumi.Impact.Port.Hull.interior_feasible
#print axioms Kasumi.Impact.Port.Hull.reject_iff
#print axioms Kasumi.Impact.Port.Hull.compatible_exact
