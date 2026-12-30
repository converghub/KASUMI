import ImpactDiffuseFrontShearSharedGrid

/-!
Clip every grid interval at the upstream entropy. Lower and upper tangent bounds still hold on
the remaining segment. In particular the table remains valid if a mixed state happens to
coincide with an interior temperature site.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

variable (D : Regime) (G : Plane → ℝ) (y : ℝ) (n i : ℕ)

def clipped := max (ent D false y) (levelAt D n i)
def portion := clipped D y n (i+1) - clipped D y n i
def readingAt := pad (readings D G n) i

theorem clipped_first : clipped D y n 0 = ent D false y :=
  max_eq_left (lower_level D n y).le

theorem clipped_final : clipped D y n (n+1) = stopEntropy D := by
  rw [clipped,upper_level,max_eq_right (sub_pos.mp (width_pos D y)).le]

theorem portion_bounds : 0 ≤ portion D y n i ∧ portion D y n i ≤ meshWidth n := by
  have hp := levels_increasing D n (Nat.lt_succ_self i)
  rw [portion,clipped,clipped]
  refine ⟨sub_nonneg.mpr (max_le_max le_rfl hp.le),?_⟩
  rcases le_total (ent D false y) (levelAt D n (i+1)) with h|h
  · rw [max_eq_right h,←mesh_step D n i]
    exact sub_le_sub_left (le_max_right _ _) _
  rw [max_eq_left h,max_eq_left (hp.le.trans h),sub_self]
  exact (mesh_positive n).le

variable {D G} (hg : Common D.toMedium G)

include hg in
theorem reading_lower (hi : i ≤ n) :
    readingAt D G n i ≤ temperature D G (clipped D y n i) := by
  cases i with
  | zero => exact (temp_positive hg _).le
  | succ j =>
    rw [readingAt,pad_temperature D G _ _ hg (Nat.le_of_succ_le hi)]
    exact (increasing_temperature hg).monotone (le_max_right _ _)

include hg in
theorem reading_increases (hi : i ≤ n) :
    readingAt D G n i < readingAt D G n (i+1) := by
  rw [readingAt,readingAt,pad_temperature D G n i hg hi]
  cases i with
  | zero => exact temp_positive hg _
  | succ j =>
    rw [pad_temperature D G n j hg (Nat.le_of_succ_le hi)]
    exact increasing_temperature hg (levels_increasing D n (Nat.lt_succ_self _))

include hg in
theorem portion_enclosure (hi : i ≤ n) :
    let d := portion D y n i
    let a := reducedEnergy D G (clipped D y n (i+1)) - reducedEnergy D G (clipped D y n i)
    d*readingAt D G n i ≤ a ∧ a ≤ d*readingAt D G n (i+1) := by
  have h := (portion_bounds D y n i).1
  rcases h.eq_or_lt with he|he
  · have hh := sub_eq_zero.mp (show clipped D y n (i+1) - clipped D y n i = 0 from he.symm)
    simp [hh,←he]
  have hh : clipped D y n i < clipped D y n (i+1) := sub_pos.mp he
  have hu : clipped D y n (i+1) = levelAt D n (i+1) := by
    apply max_eq_right
    by_contra! hn
    rw [show clipped D y n (i+1) = ent D false y from max_eq_left hn.le] at hh
    exact (not_lt_of_ge (le_max_left _ _)) hh
  have hs := energy_step hg hh
  refine ⟨(mul_le_mul_of_nonneg_left (reading_lower y n i hg hi) h).trans hs.1.le,?_⟩
  apply hs.2.le.trans
  rw [readingAt,pad_temperature D G n i hg hi,hu,portion,hu]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.clipped_first
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.clipped_final
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.portion_bounds
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reading_lower
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reading_increases
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.portion_enclosure
