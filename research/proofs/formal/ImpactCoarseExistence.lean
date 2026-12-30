import ImpactCoarseLimit

/-! A nonvacuous class of refining meshes. Assign a point to the first
ball in a finite cover. Overlaps and cells of zero volume require no
separate convention in the integral projection. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Filter Finset
open scoped Topology

theorem first_cover {n : ℕ} (U : Fin n → Set Vec)
    (h : ∀ i, MeasurableSet (U i)) (hc : ∀ p, ∃ i, p ∈ U i) :
    ∃ f : Vec → Fin n, (∀ i, MeasurableSet {p | f p = i}) ∧ ∀ p, p ∈ U (f p) := by
  classical
  let K (p : Vec) := univ.filter fun i => p ∈ U i
  have hk (p : Vec) : (K p).Nonempty := by
    obtain ⟨i,hi⟩ := hc p
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let f (p : Vec) := (K p).min' (hk p)
  have hf (p : Vec) : p ∈ U (f p) := (mem_filter.mp ((K p).min'_mem (hk p))).2
  refine ⟨f,fun i => ?_,hf⟩
  have he : {p | f p = i} = U i ∩ ⋂ j : Fin n, ⋂ (_ : j < i), (U j)ᶜ := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff]
    constructor
    · intro e
      subst i
      refine ⟨hf p,fun j hj hmem => ?_⟩
      exact (not_le.mpr hj) ((K p).min'_le j (mem_filter.mpr ⟨mem_univ _,hmem⟩))
    rintro ⟨hi,hj⟩
    exact le_antisymm ((K p).min'_le i (mem_filter.mpr ⟨mem_univ _,hi⟩))
      (le_of_not_gt fun hlt => hj _ hlt (hf p))
  rw [he]
  exact (h i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (h j).compl)

theorem mesh_cover {E : Set Vec} (hc : IsCompact E) (hp : E.Nonempty) {ε : ℝ}
    (he : 0 < ε) : ∃ n : ℕ, ∃ M : Mesh (Fin n),
      (∀ i, M.tag i ∈ E) ∧ ∀ p ∈ E, dist (representative M p) p < ε := by
  classical
  obtain ⟨K,hk,hf,hu⟩ := hc.finite_cover_balls he
  letI := hf.fintype
  let tag (i : Fin (Fintype.card K)) := ((Fintype.equivFin K).symm i).val
  have ht (i) : tag i ∈ E := hk ((Fintype.equivFin K).symm i).property
  have hb (p : Vec) (h : p ∈ E) : ∃ i, p ∈ Metric.ball (tag i) ε := by
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hu h)
    obtain ⟨hx,hh⟩ := Set.mem_iUnion.mp hx
    exact ⟨Fintype.equivFin K ⟨x,hx⟩,by simpa [tag] using hh⟩
  let U := fun i => Metric.ball (tag i) ε ∪ Eᶜ
  have ha (p : Vec) : ∃ i, p ∈ U i := by
    by_cases h : p ∈ E
    · obtain ⟨i,hi⟩ := hb p h
      exact ⟨i,Or.inl hi⟩
    obtain ⟨y,hy⟩ := hp
    obtain ⟨i,_⟩ := hb y hy
    exact ⟨i,Or.inr h⟩
  obtain ⟨f,hf',hp'⟩ := first_cover U
    (fun _ => measurableSet_ball.union hc.measurableSet.compl) ha
  refine ⟨_,⟨f,hf',tag⟩,ht,fun p h => ?_⟩
  rw [dist_comm]
  exact (hp' p).resolve_right (fun h' => h' h)

theorem fine_meshes {S : Stack} (w : Window S) :
    ∃ n : ℕ → ℕ, ∃ G : ∀ m, Mesh (Fin (n m)),
      (∀ m i, (G m).tag i ∈ footprint w.left w.right) ∧
      Shrinks G (domain w) := by
  have hc : IsCompact (footprint w.left w.right) := isCompact_Icc
  have hp : (footprint w.left w.right).Nonempty :=
    ⟨0,(footprint_iff _).mpr ⟨⟨w.left_neg.le,(S.deep.trans w.right_gt).le⟩,
      ⟨le_rfl,zero_le_one⟩,le_rfl,zero_le_one⟩⟩
  choose n G ht he using fun m : ℕ => mesh_cover hc hp
    (show (0:ℝ) < 1 / ((m:ℝ) + 1) by positivity)
  refine ⟨n,G,ht,shrinks_by_size G tendsto_one_div_add_atTop_nhds_zero_nat ?_⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet (footprint w.left w.right)
    from measurableSet_Icc)] with p h
  exact fun m => (he m p h).le

theorem recoverable (d : Setup) {S : Stack} (w : Window S) (h : S.Oriented) :
    ∃ n : ℕ → ℕ, ∃ G : ∀ m, Mesh (Fin (n m)),
      (∀ m i, (G m).tag i ∈ footprint w.left w.right) ∧
      Shrinks G (domain w) ∧
      (∀ t ∈ Set.Icc w.start w.finish,
        Tendsto (fun m => coarseStorage d w (pieces (G m) (domain w)) t)
          atTop (𝓝 (stored d w t))) ∧
      Tendsto (fun m => shift d w (pieces (G m) (domain w))) atTop (𝓝 0) := by
  obtain ⟨n,G,ht,he⟩ := fine_meshes w
  exact ⟨n,G,ht,he,fun _ hv => storage_limit d w G h hv ht he,shift_limit d w G h ht he⟩

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.first_cover
#print axioms Kasumi.Impact.Coarse.mesh_cover
#print axioms Kasumi.Impact.Coarse.fine_meshes
#print axioms Kasumi.Impact.Coarse.recoverable
