import ImpactAtlasGraph

/-! Measurability and local boundedness suffice for all cutoff limits. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

structure Nice {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] (f : Y → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ K : Set Y, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, ‖f x‖ ≤ M

structure Test (φ : Scalar) : Prop where
  smooth : ContDiff ℝ 1 φ
  cpt : HasCompactSupport φ

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] {f g : Y → ℝ}

theorem nice [OpensMeasurableSpace Y] (h : Continuous f) : Nice f :=
  ⟨h.measurable,fun _ hk => hk.exists_bound_of_continuousOn h.continuousOn⟩

namespace Nice

theorem bound_all (h : Nice f) (hf : HasCompactSupport f) :
    ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M,hm⟩ := h.bound (tsupport f) hf
  refine ⟨max M 0,fun x => ?_⟩
  by_cases hx : f x = 0
  · simp [hx]
  exact (hm x (subset_tsupport f hx)).trans (le_max_left _ _)

theorem integrable [OpensMeasurableSpace Y] [T2Space Y] (h : Nice f) (hf : HasCompactSupport f)
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] : Integrable f μ := by
  obtain ⟨M,hm⟩ := h.bound_all hf
  have hc : IsCompact (tsupport f) := hf
  have hi : Integrable ((tsupport f).indicator (fun _ => M)) μ :=
    (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const.mpr (.inr hc.measure_lt_top))
  apply hi.mono' h.meas.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx]
    exact hm x
  rw [indicator_of_not_mem hx,show f x = 0 from by by_contra e; exact hx (subset_tsupport f e),
    norm_zero]

theorem mul (hf : Nice f) (hg : Nice g) : Nice (fun x => f x * g x) := by
  refine ⟨hf.meas.mul hg.meas,fun K hk => ?_⟩
  obtain ⟨u,hu⟩ := hf.bound K hk
  obtain ⟨v,hv⟩ := hg.bound K hk
  refine ⟨u*v,fun x hx => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hu x hx) (hv x hx) (norm_nonneg _) ((norm_nonneg _).trans (hu x hx))

theorem add (hf : Nice f) (hg : Nice g) : Nice (fun x => f x + g x) := by
  refine ⟨hf.meas.add hg.meas,fun K hk => ?_⟩
  obtain ⟨u,hu⟩ := hf.bound K hk
  obtain ⟨v,hv⟩ := hg.bound K hk
  exact ⟨u+v,fun x hx => (norm_add_le _ _).trans (add_le_add (hu x hx) (hv x hx))⟩

theorem choose {A : Set Y} (ha : MeasurableSet A) (hf : Nice f) (hg : Nice g)
    [DecidablePred (· ∈ A)] : Nice (A.piecewise f g) := by
  refine ⟨hf.meas.piecewise ha hg.meas,fun K hk => ?_⟩
  obtain ⟨u,hu⟩ := hf.bound K hk
  obtain ⟨v,hv⟩ := hg.bound K hk
  refine ⟨max u v,fun x hx => ?_⟩
  rw [piecewise]
  split
  · exact le_max_of_le_left (hu x hx)
  exact le_max_of_le_right (hv x hx)

theorem restrict [OpensMeasurableSpace Y] {A : Set Y} (hf : Nice f) (ha : MeasurableSet A) :
    Nice (A.indicator f) := by
  classical
  simpa only [indicator,Set.piecewise] using Nice.choose ha hf
    (nice (continuous_const (y := (0:ℝ))))

theorem comp {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [BorelSpace Y] {u : Z → Y} (hf : Nice f)
    (hu : Continuous u) : Nice (fun y => f (u y)) := by
  refine ⟨hf.meas.comp hu.measurable,fun K hk => ?_⟩
  obtain ⟨M,hm⟩ := hf.bound _ (hk.image hu)
  exact ⟨M,fun x hx => hm _ (mem_image_of_mem _ hx)⟩

end Nice

theorem nice_sum {ι : Type} [Fintype ι] {f : ι → Y → ℝ}
    (hf : ∀ i, Nice (f i)) : Nice (fun x => ∑ i, f i x) := by
  refine ⟨Finset.measurable_sum _ (fun i _ => (hf i).meas),fun K hk => ?_⟩
  choose M hm using fun i => (hf i).bound K hk
  exact ⟨∑ i, M i, fun x hx =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hm i x hx)⟩

theorem face_support (g : Graph) {φ : Scalar} (h : HasCompactSupport φ) :
    HasCompactSupport (fun y => φ (face g y)) :=
  .of_support_subset_isCompact
    (IsCompact.image (s := tsupport φ) h (project_smooth g.n).continuous)
    (fun y hy => ⟨face g y,subset_tsupport φ hy,project_ins _ _ _⟩)

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.nice
#print axioms Kasumi.Impact.Atlas.Nice.bound_all
#print axioms Kasumi.Impact.Atlas.Nice.integrable
#print axioms Kasumi.Impact.Atlas.Nice.mul
#print axioms Kasumi.Impact.Atlas.Nice.add
#print axioms Kasumi.Impact.Atlas.Nice.choose
#print axioms Kasumi.Impact.Atlas.Nice.restrict
#print axioms Kasumi.Impact.Atlas.Nice.comp
#print axioms Kasumi.Impact.Atlas.nice_sum
#print axioms Kasumi.Impact.Atlas.face_support
