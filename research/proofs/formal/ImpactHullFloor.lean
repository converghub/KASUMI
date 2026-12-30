import ImpactHullPrice

/-! Sharpness in the physical image. The narrower observations supply lower bounds on every possible error certificate. Closed optimizers are allowed only by the density argument. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


theorem limit (hp : Interior F u) (hv : Closed F v) {g : QHeat} {B : ℝ}
    (hh : ∀ z, Pattern (liftV ℝ strict) z →
      Within (liftM ℝ F.hi) (liftM ℝ F.lo) (liftV ℝ F.y) (liftV ℝ F.r) z →
      pair (liftV ℝ g) z ≤ B) : (↑(pair g v):ℝ) ≤ B := by
  have hf : Outer (liftM ℝ F.hi) (liftM ℝ F.lo) (liftV ℝ F.y) (liftV ℝ F.r)
      (liftV ℝ strict) := (cast_outer strict_nonnegative).mpr (outer_iff.mpr ⟨_,hp⟩)
  rw [←cast_pair]
  exact Price.closed_upper (fun j => Rat.cast_nonneg.mpr (strict_nonnegative j)) hf
    (fun z hz he => hh z hz (rows_iff.mp he)) (fun j => Rat.cast_nonneg.mpr (hv.1 j))
    (rows_iff.mpr (cast_within.mpr hv.2))

theorem floor_bounds (h : Ready F) (hb : Checked F.p F.t b)
    (hp : Interior F u) (hv : Closed F v) (hh : Safe F b.atom c R) :
    c-R ≤ (↑(pair b.upper v):ℝ) ∧ (↑(pair b.lower v):ℝ) ≤ c+R := by
  have he (z : Heat) (hz : Pattern (liftV ℝ strict) z)
      (hy : Within (liftM ℝ F.hi) (liftM ℝ F.lo) (liftV ℝ F.y) (liftV ℝ F.r) z) :
      |pair (b.actual F.t) z-c| ≤ R := by
    have hg := hh (decode z) (charts.mpr hz) (sufficient h hz hy)
    rwa [←linear,encode_decode] at hg
  constructor
  · have hm : (↑(pair (-b.upper) v):ℝ) ≤ R-c := by
      apply limit hp hv
      intro z hz hy
      have hx := (abs_le.mp (he z hz hy)).1
      have hu : pair (b.actual F.t) z ≤ pair (liftV ℝ b.upper) z := by
        rw [Price.pair_swap,Price.pair_swap (liftV ℝ b.upper)]
        exact pair_mono (fun j => (hz j).1) (fun j => (endpoint h.1 h.2.1 hb j).2)
      rw [←Price.cast_negative,Price.pair_negative]
      linarith only [hx,hu]
    rw [Price.pair_negative,Rat.cast_neg] at hm
    linarith only [hm]
  apply limit hp hv
  intro z hz hy
  have hx := (abs_le.mp (he z hz hy)).2
  have hu : pair (liftV ℝ b.lower) z ≤ pair (b.actual F.t) z := by
    rw [Price.pair_swap,Price.pair_swap (b.actual F.t)]
    exact pair_mono (fun j => (hz j).1) (fun j => (endpoint h.1 h.2.1 hb j).1)
  linarith only [hx,hu]

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.limit
#print axioms Kasumi.Impact.Port.Hull.floor_bounds
