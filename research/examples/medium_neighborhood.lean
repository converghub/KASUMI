import medium_local
import Mathlib.Topology.MetricSpace.Thickening

/-! Choose one Lipschitz constant and one positive radius along a compact
set of admissible states. Bounds for pairs of states must also cover pairs
that belong to different local neighborhoods. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Metric Filter
open scoped NNReal Topology

variable {E : Type} [NormedAddCommGroup E]

theorem compact_lip {f : E → E} {A U : Set E} (hA : IsCompact A) (ho : IsOpen U)
    (ha : A ⊆ U) (hf : ∀ y ∈ U, NearLip f y) :
    ∃ (r : ℝ) (K : ℝ≥0) (V : Set E), 0 < r ∧ V ⊆ U ∧ LipschitzOnWith K f V ∧
      ∀ x ∈ A, closedBall x r ⊆ V := by
  obtain ⟨s,hs,hU⟩ := hA.exists_cthickening_subset_open ho ha
  let D (K : ℝ≥0) := {p : E × E | dist (f p.1) (f p.2) ≤ (K : ℝ) * dist p.1 p.2}
  have hm : Monotone (fun K => interior (D K)) := by
    intro K L h
    exact interior_mono fun p hp => le_trans hp
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) dist_nonneg)
  have hc : A ×ˢ A ⊆ ⋃ K, interior (D K) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hfx := hf x (ha hx)
    apply mem_iUnion.mpr
    by_cases he : x = y
    · subst y
      obtain ⟨K,S,hS,hK⟩ := hfx
      exact ⟨K,mem_interior_iff_mem_nhds.mpr (mem_of_superset (prod_mem_nhds hS hS)
        fun p hp => hK.dist_le_mul _ hp.1 _ hp.2)⟩
    · obtain ⟨C,hC⟩ := exists_gt (dist (f x) (f y) / dist x y)
      have hC₀ := (div_nonneg dist_nonneg dist_nonneg).trans hC.le
      have hl : ContinuousAt (fun p : E × E => dist (f p.1) (f p.2)) (x,y) :=
        (hfx.at_continuous.comp continuousAt_fst).dist
          ((hf y (ha hy)).at_continuous.comp continuousAt_snd)
      have hr' : ContinuousAt (fun p : E × E => C * dist p.1 p.2) (x,y) := by fun_prop
      have hs := hl.eventually_lt hr' ((div_lt_iff₀ (dist_pos.mpr he)).mp hC)
      exact ⟨⟨C,hC₀⟩,mem_interior_iff_mem_nhds.mpr (hs.mono fun _ h => h.le)⟩
  obtain ⟨K,hK⟩ := (hA.prod hA).elim_directed_cover (fun K => interior (D K))
    (fun _ => isOpen_interior) hc (directed_of_isDirected_le (fun _ _ h => hm h))
  obtain ⟨r,hr,hR⟩ := (hA.prod hA).exists_cthickening_subset_open isOpen_interior hK
  let V := {y | ∃ x ∈ A, y ∈ closedBall x (min s r)}
  refine ⟨min s r,K,V,lt_min hs hr,?_,LipschitzOnWith.of_dist_le_mul ?_,
    fun x hx _ h => ⟨x,hx,h⟩⟩
  · rintro y ⟨x,hx,hy⟩
    exact hU (closedBall_subset_cthickening hx s
      (closedBall_subset_closedBall (min_le_left _ _) hy))
  · rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩
    change (x,y) ∈ D K
    apply interior_subset (hR (closedBall_subset_cthickening
      (show (a,b) ∈ A ×ˢ A from ⟨ha,hb⟩) r ?_))
    rw [mem_closedBall, Prod.dist_eq]
    exact (max_le (mem_closedBall.mp hx) (mem_closedBall.mp hy)).trans (min_le_right _ _)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.compact_lip
