import ImpactCoarseMoments

/-! Conservative refinement for arbitrary finite decompositions of a
spatial measure. The decrease is strict exactly when a nonempty child
has a different mass-weighted velocity. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled MeasureTheory Finset

variable {C P : Type*} [Fintype C] [Fintype P]
  {f : Frame} {μ : Measure Vec} {ν : C → Measure Vec}

theorem piece_le (hm : μ = ∑ j, ν j) (j : C) : ν j ≤ μ := by
  classical
  rw [hm,←sum_erase_add _ _ (mem_univ j)]
  exact Measure.le_add_left le_rfl

theorem moments_piece (h : Moments f μ) (hm : μ = ∑ j, ν j) (j : C) :
    Moments f (ν j) := moments_mono h (piece_le hm j)

theorem partition_integral (hm : μ = ∑ j, ν j) {g : Vec → ℝ} (hg : Integrable g μ) :
    (∫ p, g p ∂μ) = ∑ j, ∫ p, g p ∂ν j := by
  rw [hm]
  exact integral_finset_sum_measure fun j _ => hg.mono_measure (piece_le hm j)

theorem partition_thermal (h : Moments f μ) (hm : μ = ∑ j, ν j) :
    thermalCell f μ = ∑ j, thermalCell f (ν j) :=
  partition_integral hm h.thermal

theorem partition_conserved (h : Moments f μ) (hm : μ = ∑ j, ν j) :
    massCell f μ = ∑ j, massCell f (ν j) ∧
    (∀ k, massCell f μ * mean f μ k =
      ∑ j, massCell f (ν j) * mean f (ν j) k) ∧
    energyCell f μ = ∑ j, energyCell f (ν j) := by
  refine ⟨partition_integral hm h.density,fun k => ?_,
    partition_integral hm (conserved_integrable h)⟩
  rw [momentum_exact h,partition_integral hm (h.first k)]
  exact sum_congr rfl fun j _ => (momentum_exact (moments_piece h hm j) k).symm

def drop (f : Frame) (μ ν : Measure Vec) (k : Axis) :=
  massCell f ν * (mean f ν k - mean f μ k)^2 / 2

theorem drop_nonneg (h : Moments f μ) (hm : μ = ∑ j, ν j) (j : C) (k : Axis) :
    0 ≤ drop f μ (ν j) k :=
  div_nonneg (mul_nonneg (mass_nonneg (moments_piece h hm j)) (sq_nonneg _)) zero_le_two

theorem refine_axis (h : Moments f μ) (hm : μ = ∑ j, ν j) (k : Axis) :
    variance f μ k = ∑ j, (variance f (ν j) k + drop f μ (ν j) k) := by
  rw [variance,partition_integral hm (centered_integrable h k _)]
  exact sum_congr rfl fun j _ => parallel_axis (moments_piece h hm j) k _

theorem refinement (h : Moments f μ) (hm : μ = ∑ j, ν j) :
    hidden f μ - (∑ j, hidden f (ν j)) = ∑ j, ∑ k, drop f μ (ν j) k := by
  unfold hidden
  simp only [refine_axis h hm]
  rw [sum_comm (f := fun k j => variance f (ν j) k + drop f μ (ν j) k)]
  simp only [sum_add_distrib,add_sub_cancel_left]

theorem resolved_drop (h : Moments f μ) (hm : μ = ∑ j, ν j) :
    resolved f μ - (∑ j, resolved f (ν j)) = ∑ j, ∑ k, drop f μ (ν j) k := by
  rw [←refinement h hm,←conservative_identity h,partition_thermal h hm]
  have e (j : C) := (conservative_identity (moments_piece h hm j)).symm
  simp only [e,sum_sub_distrib]
  ring

theorem monotone_refinement (h : Moments f μ) (hm : μ = ∑ j, ν j) :
    (∑ j, hidden f (ν j)) ≤ hidden f μ := by
  rw [←sub_nonneg,refinement h hm]
  exact sum_nonneg fun j _ => sum_nonneg fun k _ => drop_nonneg h hm j k

theorem strict_refinement (h : Moments f μ) (hm : μ = ∑ j, ν j) :
    (∑ j, hidden f (ν j)) < hidden f μ ↔
      ∃ j, ν j ≠ 0 ∧ ∃ k, mean f (ν j) k ≠ mean f μ k := by
  rw [←sub_pos,refinement h hm]
  have he (j : C) : 0 ≤ ∑ k, drop f μ (ν j) k :=
    sum_nonneg fun k _ => drop_nonneg h hm j k
  constructor
  · intro hp
    by_contra! hb
    apply hp.ne'
    apply sum_eq_zero
    intro j _
    by_cases hj : ν j = 0
    · simp [drop,hj,massCell]
    simp [drop,hb j hj]
  rintro ⟨j,hj,k,hk⟩
  have hd : 0 < drop f μ (ν j) k :=
    half_pos (mul_pos (mass_pos (moments_piece h hm j) hj)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)))
  exact (hd.trans_le (single_le_sum (f := drop f μ (ν j))
    (fun k _ => drop_nonneg h hm j k) (mem_univ k))).trans_le
      (single_le_sum (f := fun j => ∑ k, drop f μ (ν j) k) (fun j _ => he j) (mem_univ j))

/-- The energy coordinate has already had the cell integral of stored
elastic energy subtracted. Temperature does not enter the projection. -/
def project (g : P → Frame) (ν : C → Measure Vec) (T : C → P → ℝ) :
    FaceHeat.State C P Axis where
  m := fun j i => massCell (g i) (ν j)
  u := fun j i => mean (g i) (ν j)
  E := fun j i => energyCell (g i) (ν j)
  T := T

def bias (g : P → Frame) (ν : C → Measure Vec) := ∑ j, ∑ i, hidden (g i) (ν j)

theorem projection_identity {g : P → Frame}
    (h : ∀ i, Moments (g i) μ) (hm : μ = ∑ j, ν j) (T : C → P → ℝ) :
    FaceHeat.internal (project g ν T) - (∑ i, thermalCell (g i) μ) = bias g ν := by
  rw [FaceHeat.unpack]
  have he (i : P) := partition_thermal (h i) hm
  simp only [he]
  rw [sum_comm (f := fun i j => thermalCell (g i) (ν j)),bias,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun i _ => conservative_identity (moments_piece (h i) hm j)

theorem bias_nonneg {g : P → Frame} (h : ∀ i, Moments (g i) μ) (hm : μ = ∑ j, ν j) :
    0 ≤ bias g ν :=
  sum_nonneg fun j _ => sum_nonneg fun i _ => hidden_nonneg (moments_piece (h i) hm j)

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.piece_le
#print axioms Kasumi.Impact.Coarse.moments_piece
#print axioms Kasumi.Impact.Coarse.partition_integral
#print axioms Kasumi.Impact.Coarse.partition_thermal
#print axioms Kasumi.Impact.Coarse.partition_conserved
#print axioms Kasumi.Impact.Coarse.drop_nonneg
#print axioms Kasumi.Impact.Coarse.refine_axis
#print axioms Kasumi.Impact.Coarse.refinement
#print axioms Kasumi.Impact.Coarse.resolved_drop
#print axioms Kasumi.Impact.Coarse.monotone_refinement
#print axioms Kasumi.Impact.Coarse.strict_refinement
#print axioms Kasumi.Impact.Coarse.projection_identity
#print axioms Kasumi.Impact.Coarse.bias_nonneg
