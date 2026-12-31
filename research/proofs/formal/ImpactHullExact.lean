import ImpactHullGap

/-! Singleton sensor and objective coefficients yield an exact price, including arbitrary perturbations of the estimator away from its unique minimax centre. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


theorem singleton (h : Ready F) (hb : Checked F.p F.t b)
    (he : F.lo = F.hi) (hf : b.lower = b.upper) :
    Safe F b.atom c R ↔ Robust F b c R := by
  refine ⟨?_,guarantee h hb⟩
  intro hh z hz hy v hv
  have hc : Within (liftM ℝ F.hi) (liftM ℝ F.lo) (liftV ℝ F.y) (liftV ℝ F.r) z := by
    rwa [he] at *
  have hu : v = b.actual F.t := by
    funext j
    have ht := endpoint h.1 h.2.1 hb j
    rw [hf] at hv ht
    exact (le_antisymm (hv j).2 (hv j).1).trans (le_antisymm ht.1 ht.2)
  have ha := hh (decode z) (charts.mpr hz) (sufficient h hz hc)
  rw [hu]
  rwa [←linear,encode_decode] at ha

theorem exact_radius (h : Ready F) (hp : Feasible F u) {s : Rate n} (hs : Priced F b s)
    (he : F.lo = F.hi) (hf : b.lower = b.upper) :
    Safe F b.atom c R ↔ ↑(spread F s) + |c-↑(midpoint F s)| ≤ R :=
  (singleton h hs.1 he hf).trans (rational h hp hs)

theorem exact_best (h : Ready F) (hp : Feasible F u) {s : Rate n} (hs : Priced F b s)
    (he : F.lo = F.hi) (hf : b.lower = b.upper) :
    Best F b.atom (spread F s) ∧
      ∀ c, Safe F b.atom c (spread F s) ↔ c = ↑(midpoint F s) := by
  refine ⟨⟨⟨_,price h hp hs⟩,fun c R hc =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans ((exact_radius h hp hs he hf).mp hc)⟩,?_⟩
  intro c
  rw [exact_radius h hp hs he hf]
  simp [sub_eq_zero]

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.singleton
#print axioms Kasumi.Impact.Port.Hull.exact_radius
#print axioms Kasumi.Impact.Port.Hull.exact_best
