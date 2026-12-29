import ImpactCoarseTrace

/-! A cellwise square remainder and the unused mixed volume give
a sharp deficit formula. Saturation requires optimal cuts in every
mixed cell, including on nonmatching rectangular grids. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory Finset

def penalty (D : Front) (x : ℝ) (μ : Measure Vec) : ℝ :=
  imbalance D (μ.real (Plane x)) (μ.real (Plane x)ᶜ)^2 /
    cutMass D (μ.real (Plane x)) (μ.real (Plane x)ᶜ)

variable {μ : Measure Vec} {f : Frame} {D : Front} {l r x H : ℝ}

theorem penalty_nonneg (D : Front) (hm : Mixed x μ) : 0 ≤ penalty D x μ :=
  div_nonneg (sq_nonneg _) (cutMass_pos D hm.1.le hm.2.le (add_pos hm.1 hm.2)).le

theorem penalty_zero (D : Front) (hm : Mixed x μ) :
    penalty D x μ = 0 ↔
      Real.sqrt D.a * μ.real (Plane x) = Real.sqrt D.b * μ.real (Plane x)ᶜ := by
  have he := cutMass_pos D hm.1.le hm.2.le (add_pos hm.1 hm.2)
  simp [penalty,imbalance,he.ne',sub_eq_zero]

theorem pure_axis (h : Moments f μ) (hc : Cut f μ 0 D (Plane x)) (hp : ¬Mixed x μ) :
    variance f μ 0 = 0 := by
  rw [cut_variance h hc]
  by_cases hl : 0 < μ.real (Plane x)
  · have hr := le_antisymm (le_of_not_gt (fun he => hp ⟨hl,he⟩)) measureReal_nonneg
    simp [jumpCost,hr]
  simp [jumpCost,le_antisymm (le_of_not_gt hl) measureReal_nonneg]

theorem mixed_remainder [IsFiniteMeasure μ] (h : Moments f μ)
    (hc : Cut f μ 0 D (Plane x)) (hm : Mixed x μ) :
    peak D * μ.real Set.univ - variance f μ 0 = peak D * penalty D x μ := by
  rw [cut_variance h hc,←measureReal_add_measureReal_compl hc.measurable,
    exact_gap D (cutMass_pos D hm.1.le hm.2.le (add_pos hm.1 hm.2)),penalty,mul_div_assoc]

variable {C : Type*} [Fintype C] {m : C → Measure Vec}

theorem margin (h : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hp : slab l r = ∑ j, m j) (H : ℝ) :
    peak D * H - (∑ j, variance f (m j) 0) =
      peak D * ((H - ∑ j ∈ crossed x m, (m j).real Set.univ) +
        ∑ j ∈ crossed x m, penalty D x (m j)) := by
  letI := finite_slab l r
  have he : (∑ j ∈ crossed x m, variance f (m j) 0) = ∑ j, variance f (m j) 0 := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    exact pure_axis (moments_piece h hp j) (cut_mono hc (piece_le hp j))
      (fun e => hj (mem_crossed.mpr e))
  have hs : (∑ j ∈ crossed x m, (peak D * (m j).real Set.univ - variance f (m j) 0)) =
      ∑ j ∈ crossed x m, peak D * penalty D x (m j) := by
    apply sum_congr rfl
    intro j hj
    letI := isFiniteMeasure_of_le _ (piece_le hp j)
    exact mixed_remainder (moments_piece h hp j) (cut_mono hc (piece_le hp j))
      (mem_crossed.mp hj)
  rw [sum_sub_distrib,←mul_sum,he,←mul_sum] at hs
  linear_combination hs

theorem margin_nonneg (hp : slab l r = ∑ j, m j) (hh : 0 ≤ H)
    (hw : ∀ j, SliceTest x H (m j)) (D : Front) :
    0 ≤ H - ∑ j ∈ crossed x m, (m j).real Set.univ ∧
    0 ≤ ∑ j ∈ crossed x m, penalty D x (m j) :=
  ⟨sub_nonneg.mpr (crossed_budget hp hh hw),sum_nonneg fun _ hj =>
    penalty_nonneg D (mem_crossed.mp hj)⟩

theorem slice_bound (h : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hp : slab l r = ∑ j, m j) (hh : 0 ≤ H) (hw : ∀ j, SliceTest x H (m j)) :
    (∑ j, variance f (m j) 0) ≤ peak D * H := by
  rw [←sub_nonneg,margin h hc hp]
  obtain ⟨ha,hb⟩ := margin_nonneg hp hh hw D
  exact mul_nonneg (peak_nonneg D) (add_nonneg ha hb)

theorem saturation (h : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hp : slab l r = ∑ j, m j) (hh : 0 ≤ H) (hw : ∀ j, SliceTest x H (m j))
    (hv : D.u ≠ D.v) :
    (∑ j, variance f (m j) 0) = peak D * H ↔
      H = (∑ j ∈ crossed x m, (m j).real Set.univ) ∧
      ∀ j ∈ crossed x m,
        Real.sqrt D.a * (m j).real (Plane x) = Real.sqrt D.b * (m j).real (Plane x)ᶜ := by
  obtain ⟨ha,hb⟩ := margin_nonneg hp hh hw D
  rw [eq_comm,←sub_eq_zero,margin h hc hp,mul_eq_zero,
    or_iff_right (peak_positive D hv).ne',add_eq_zero_iff_of_nonneg ha hb,
    sub_eq_zero,sum_eq_zero_iff_of_nonneg (fun _ hj => penalty_nonneg D (mem_crossed.mp hj))]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun hj =>
    penalty_zero D (mem_crossed.mp hj)

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.penalty_nonneg
#print axioms Kasumi.Impact.Coarse.penalty_zero
#print axioms Kasumi.Impact.Coarse.pure_axis
#print axioms Kasumi.Impact.Coarse.mixed_remainder
#print axioms Kasumi.Impact.Coarse.margin
#print axioms Kasumi.Impact.Coarse.margin_nonneg
#print axioms Kasumi.Impact.Coarse.slice_bound
#print axioms Kasumi.Impact.Coarse.saturation
