import ImpactCoarseResolution

/-! Hold one cell fixed and refine the rest of the physical box.
The signed bias tends to the signed bias of that single cell. This
allows comparisons on the *same* mesh at the two endpoints. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Filter Finset
open scoped Topology

theorem variance_mono {μ ν : Measure Vec} {f : Frame} (h : Moments f μ)
    (he : ν ≤ μ) (k : Axis) : variance f ν k ≤ variance f μ k := by
  have hm := moments_mono h he
  have hp : 0 ≤ᵐ[μ] centered f k (mean f μ k) :=
    h.positive.mono fun _ a => div_nonneg (mul_nonneg a.le (sq_nonneg _)) zero_le_two
  have hi := integral_mono_measure he hp (centered_integrable h k _)
  rw [parallel_axis hm] at hi
  exact (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (mass_nonneg hm) (sq_nonneg _)) zero_le_two)).trans hi

theorem hidden_mono {μ ν : Measure Vec} {f : Frame} (h : Moments f μ)
    (he : ν ≤ μ) : hidden f ν ≤ hidden f μ :=
  sum_le_sum fun k _ => variance_mono h he k

variable {C : Type*} (M : Mesh C) {E : Set Vec} (hE : MeasurableSet E) (z : Vec)

def focus : Mesh (Option C) := by
  classical
  refine ⟨fun p => if p ∈ E then none else some (M.cell p),?_,fun j => j.elim z M.tag⟩
  rintro (_|i)
  · simpa using hE
  have he : {p | (if p ∈ E then none else some (M.cell p)) = some i} =
      Eᶜ ∩ {p | M.cell p = i} := by
    ext p
    by_cases h : p ∈ E <;> simp [h]
  rw [he]
  exact hE.compl.inter (M.measurable i)

theorem focused (μ : Measure Vec) : pieces (focus M hE z) μ none = μ.restrict E := by
  classical
  simp [pieces,focus]

theorem remainder_le (μ : Measure Vec) (j : C) :
    pieces (focus M hE z) μ (some j) ≤ pieces M μ j := by
  classical
  apply Measure.restrict_mono _ le_rfl
  intro p hp
  by_cases h : p ∈ E <;> simp [focus,h] at hp ⊢
  exact hp

variable (d : Setup) {S : Stack} (w : Window S)

def localBias (μ : Measure Vec) (t : ℝ) := ∑ i, hidden (streams d w t i) μ
def localShift (μ : Measure Vec) := localBias d w μ w.finish - localBias d w μ w.start

theorem focus_error [Fintype C] (h : S.Oriented) {t : ℝ} (ht : t ∈ Set.Icc w.start w.finish) :
    projectionBias d w (pieces (focus M hE z) (domain w)) t -
      localBias d w ((domain w).restrict E) t ∈
        Set.Icc 0 (projectionBias d w (pieces M (domain w)) t) := by
  have hm (j : C) (i : Stream) : Moments (streams d w t i) (pieces M (domain w) j) :=
    moments_piece (actual_moments d w _ _ h ht) (partition M (domain w)) j
  unfold projectionBias bias localBias
  rw [Fintype.sum_option,focused,add_sub_cancel_left]
  exact ⟨sum_nonneg fun j _ => sum_nonneg fun i _ =>
      hidden_nonneg (moments_mono (hm j i) (remainder_le M hE z _ j)),
    sum_le_sum fun j _ => sum_le_sum fun i _ => hidden_mono (hm j i) (remainder_le M hE z _ j)⟩

variable {J : ℕ → Type*} [∀ n, Fintype (J n)] (G : ∀ n, Mesh (J n))

theorem focus_limit (h : S.Oriented) {t : ℝ} (ht : t ∈ Set.Icc w.start w.finish)
    (htags : ∀ n i, (G n).tag i ∈ footprint w.left w.right)
    (hg : Shrinks G (domain w)) :
    Tendsto (fun n => projectionBias d w (pieces (focus (G n) hE z) (domain w)) t)
      atTop (𝓝 (localBias d w ((domain w).restrict E) t)) := by
  have he (n) := focus_error (G n) hE z d w h ht
  have hv := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun n => projectionBias d w (pieces (focus (G n) hE z) (domain w)) t -
      localBias d w ((domain w).restrict E) t) tendsto_const_nhds
    (bias_limit d w G h ht htags hg) (fun n => (he n).1) (fun n => (he n).2)
  simpa only [zero_add,sub_add_cancel] using hv.add_const (localBias d w ((domain w).restrict E) t)

def attainable (d : Setup) {S : Stack} (w : Window S) : Set ℝ :=
  {v | ∃ n : ℕ, ∃ N : Mesh (Option (Fin n)), shift d w (pieces N (domain w)) = v}

theorem local_attainable (h : S.Oriented) {l r : ℝ} (hl : w.left ≤ l) (hr : r ≤ w.right) :
    localShift d w (slab l r) ∈ closure (attainable d w) := by
  obtain ⟨n,G,ht,hg⟩ := fine_meshes w
  have hs : footprint l r ⊆ footprint w.left w.right := by
    intro p hp
    obtain ⟨hx,hy⟩ := (footprint_iff _).mp hp
    exact (footprint_iff _).mpr ⟨⟨hl.trans hx.1,hx.2.trans hr⟩,hy⟩
  have he : (domain w).restrict (footprint l r) = slab l r :=
    Measure.restrict_restrict_of_subset hs
  let z : Vec := ![(l+r)/2,0,0]
  have hb : MeasurableSet (footprint l r) := measurableSet_Icc
  have hv := (focus_limit hb z d w G h ⟨(ordered_time w).le,le_rfl⟩ ht hg).sub
    (focus_limit hb z d w G h ⟨le_rfl,(ordered_time w).le⟩ ht hg)
  rw [he] at hv
  exact mem_closure_of_tendsto hv (Eventually.of_forall fun i => ⟨n i,focus (G i) hb z,rfl⟩)

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.variance_mono
#print axioms Kasumi.Impact.Coarse.hidden_mono
#print axioms Kasumi.Impact.Coarse.focused
#print axioms Kasumi.Impact.Coarse.remainder_le
#print axioms Kasumi.Impact.Coarse.focus_error
#print axioms Kasumi.Impact.Coarse.focus_limit
#print axioms Kasumi.Impact.Coarse.local_attainable
