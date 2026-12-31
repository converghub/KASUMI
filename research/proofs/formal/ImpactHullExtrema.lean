import ImpactHullMach

/-! Strict, actually attainable trials arbitrarily close to the two inner support bounds. The material, drive and unsampled profile may vary between the two trials. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}

open Coupled Atlas Atlas.Realization
open Crossing (Profile Params)
open Rail (Rig)
open Rim (Arc)


variable {s : Setting} {d : Pin}

theorem approaches (h : Ready F) (hs : Allowed s)
    (hu : Interior F u) (hv : Closed F v) (hδ : 0 < R) (a : QHeat) :
    ∃ x r g, Trial s F.t x r g ∧ Obs F s r g ∧
      ↑(pair a v)-R < pair (liftV ℝ a) (encode x) := by
  have hf : Outer (liftM ℝ F.hi) (liftM ℝ F.lo) (liftV ℝ F.y) (liftV ℝ F.r)
      (liftV ℝ strict) := (cast_outer strict_nonnegative).mpr (outer_iff.mpr ⟨_,hu⟩)
  have he : ↑(pair a v)-R < pair (liftV ℝ a) (liftV ℝ v) := by
    rw [cast_pair]
    exact sub_lt_self _ hδ
  obtain ⟨z,hz,hc,ht⟩ := Price.approximate
    (fun j => Rat.cast_nonneg.mpr (strict_nonnegative j)) hf
    (fun j => Rat.cast_nonneg.mpr (hv.1 j)) (rows_iff.mpr (cast_within.mpr hv.2)) he
  obtain ⟨r,g,hr⟩ := (attainable hs (Rat.cast_pos.mpr h.1)).mpr (charts.mpr hz)
  exact ⟨_,r,g,hr,(obs hr).mpr (sufficient h hz (rows_iff.mp hc)),by rwa [encode_decode]⟩

theorem extremes (h : Ready F) (hs : Allowed s) (hb : Checked F.p F.t b)
    (hu : Interior F u) (hd : Pinned F d) (hδ : 0 < R) :
    (∃ x r g, Trial s F.t x r g ∧ Obs F s r g ∧ signal s F.t r g b.atom < ↑(ceilingLeft b d)+R) ∧
    (∃ x r g, Trial s F.t x r g ∧ Obs F s r g ∧ ↑(floorRight b d)-R < signal s F.t r g b.atom) := by
  constructor
  · obtain ⟨x,r,g,ht,ho,he⟩ := approaches h hs hu hd.1 hδ (-b.upper)
    refine ⟨_,r,g,ht,ho,?_⟩
    rw [Price.pair_negative,Rat.cast_neg,←Price.cast_negative,Price.pair_negative] at he
    rw [response ht,←linear,ceilingLeft,Price.pair_swap]
    rw [Price.pair_swap (liftV ℝ b.upper)] at he
    exact lt_of_le_of_lt (pair_mono (fun j => (chart.mpr (in_range ht) j).1)
      (fun j => (endpoint h.1 h.2.1 hb j).2)) (by linarith only [he])
  obtain ⟨x,r,g,ht,ho,he⟩ := approaches h hs hu hd.2 hδ b.lower
  refine ⟨_,r,g,ht,ho,?_⟩
  rw [response ht,←linear,Price.pair_swap]
  rw [Price.pair_swap (liftV ℝ b.lower)] at he
  exact lt_of_lt_of_le he (pair_mono (fun j => (chart.mpr (in_range ht) j).1)
    (fun j => (endpoint h.1 h.2.1 hb j).1))

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.approaches
#print axioms Kasumi.Impact.Port.Hull.extremes
