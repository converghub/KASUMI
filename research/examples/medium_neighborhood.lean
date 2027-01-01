import medium_local
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-! Choose one Lipschitz constant and one positive radius along a compact
set of admissible states. Bounds for pairs of states must also cover pairs
that belong to different local neighborhoods. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Metric Filter
open scoped NNReal Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_lip {f : E → E} {A U : Set E} (hA : IsCompact A) (ho : IsOpen U)
    (ha : A ⊆ U) (hf : ∀ y ∈ U, NearLip f y) :
    ∃ (r : ℝ) (K : ℝ≥0) (V : Set E), 0 < r ∧ V ⊆ U ∧ LipschitzOnWith K f V ∧
      ∀ x ∈ A, closedBall x r ⊆ V := by
  obtain ⟨r,hr,hU⟩ := hA.exists_cthickening_subset_open ho ha
  let V := cthickening r A
  have hV : IsCompact V := hA.cthickening
  let D (K : ℝ≥0) := {p : E × E | dist (f p.1) (f p.2) ≤ (K : ℝ) * dist p.1 p.2}
  have hm : Monotone (fun K => interior (D K)) := by
    intro K L h
    exact interior_mono fun p hp => le_trans hp
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) dist_nonneg)
  have hc : V ×ˢ V ⊆ ⋃ K, interior (D K) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hfx := hf x (hU hx)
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
          ((hf y (hU hy)).at_continuous.comp continuousAt_snd)
      have hr' : ContinuousAt (fun p : E × E => C * dist p.1 p.2) (x,y) := by fun_prop
      have hs := hl.eventually_lt hr' ((div_lt_iff₀ (dist_pos.mpr he)).mp hC)
      exact ⟨⟨C,hC₀⟩,mem_interior_iff_mem_nhds.mpr (hs.mono fun _ h => h.le)⟩
  obtain ⟨K,hK⟩ := (hV.prod hV).elim_directed_cover (fun K => interior (D K))
    (fun _ => isOpen_interior) hc (directed_of_isDirected_le (fun _ _ h => hm h))
  refine ⟨r,K,V,hr,hU,LipschitzOnWith.of_dist_le_mul ?_,fun _ hx => closedBall_subset_cthickening hx r⟩
  intro x hx y hy
  change (x,y) ∈ D K
  exact interior_subset (hK ⟨hx,hy⟩)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.compact_lip
