import reaction_response
import Mathlib.Topology.TietzeExtension

/-! A material acceleration on any compact set of labels can be tested in
current space if the placement is injective there. No differentiability
of the inverse and no boundary charts are required. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open MeasureTheory Coupled Reaction Set
open scoped RealInnerProductSpace

variable {m : Motion} {b : Body} {c t : ℝ} {a : ℝ → Vec → Vec}

theorem spatial_lift (hp : Continuous (m.pos t)) (hj : InjOn (m.pos t) b.region)
    {A : Vec → Vec} (ha : Continuous A) :
    ∃ d : Vec → Vec, Continuous d ∧ ∀ x ∈ b.region, d (m.pos t x) = A x := by
  letI : CompactSpace b.region := isCompact_iff_compactSpace.mp b.compact
  have he := (hp.comp (continuous_subtype_val (p := fun x => x ∈ b.region))).isClosedEmbedding
    (fun x y h => Subtype.ext (hj x.property y.property h))
  obtain ⟨d,hd⟩ := ContinuousMap.exists_extension' he
    (⟨A ∘ Subtype.val,ha.comp continuous_subtype_val⟩ : C(b.region,Vec))
  exact ⟨d,d.continuous,fun x hx => congrFun hd ⟨x,hx⟩⟩

def materialTest (m : Motion) (b : Body) (c t : ℝ) (A : Vec → Vec) :=
  m.stressFinite b c t ∧ ∀ f : Probe,
    (∫ x, pair (A x) (f.val (m.pos t x)) ∂b.mass) = m.forcing b c t f

theorem momentum_iff (h : Accelerating m b a t) :
    m.Momentum b c t ↔ m.materialTest b c t (a t) := by
  constructor
  · intro hm
    exact ⟨fun f => ⟨(hm _ f.property).1,(hm _ f.property).2.1⟩,
      fun f => acceleration_test h hm f.property⟩
  · rintro ⟨hs,he⟩ f hf
    let g : Probe := ⟨f,hf⟩
    refine ⟨(hs g).1,(hs g).2, (probe_rate h hf).congr_deriv ?_⟩
    have hv := he g
    simp only [forcing,g] at hv
    linarith only [hv]

theorem lift_inner (hp : Continuous (m.pos t)) {A d : Vec → Vec} (hd : Continuous d)
    (he : ∀ x ∈ b.region, d (m.pos t x) = A x) (f : Probe) :
    ⟪(vector_mem hp b hd).toLp _,probe hp b f⟫ =
      ∫ x, pair (A x) (f.val (m.pos t x)) ∂b.mass := by
  rw [probe_inner]
  have hi : Continuous (fun y => ⟪eu (d y),eu (f.val y)⟫) :=
    (eu.continuous.comp hd).inner (eu.continuous.comp f.property.continuous)
  refine Eq.trans (integral_congr_ae (g := fun y => ⟪eu (d y),eu (f.val y)⟫) ?_) ?_
  · filter_upwards [(vector_mem hp b hd).coeFn_toLp] with x hx
    exact congrArg (fun v => ⟪v,eu (f.val x)⟫) hx
  · rw [current,integral_map hp.aemeasurable hi.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [b.mass_inside] with x hx
    rw [eu_pair,he _ hx]

theorem material_iff (hp : Continuous (m.pos t)) {A d : Vec → Vec}
    (hd : Continuous d) (he : ∀ x ∈ b.region, d (m.pos t x) = A x) :
    m.materialTest b c t A ↔ responds hp b c ((vector_mem hp b hd).toLp _) := by
  simp only [materialTest,responds,lift_inner hp hd he]

/-- The force determines the entire continuous material acceleration on
the closed reference region, including boundary labels. -/
theorem material_unique (hp : Continuous (m.pos t)) (hj : InjOn (m.pos t) b.region)
    {A D : Vec → Vec} (ha : Continuous A) (hd : Continuous D)
    (hA : m.materialTest b c t A) (hD : m.materialTest b c t D) :
    EqOn A D b.region := by
  obtain ⟨f,hf,ef⟩ := spatial_lift hp hj ha
  obtain ⟨g,hg,eg⟩ := spatial_lift hp hj hd
  have h₁ := (material_iff hp hf ef).mp hA
  have h₂ := (material_iff hp hg eg).mp hD
  have hu := field_unique hp (fun j => (h₁.2 j).trans (h₂.2 j).symm)
  have he : ∀ᵐ y ∂m.current b t, f y = g y := by
    filter_upwards [(vector_mem hp b hf).coeFn_toLp,(vector_mem hp b hg).coeFn_toLp]
      with y hy hz
    rw [hu] at hy
    exact eu.injective (hy.symm.trans hz)
  refine Measure.eqOn_of_ae_eq (ae_mono b.mass_lower ?_) ha.continuousOn hd.continuousOn b.full
  filter_upwards [b.mass_inside,(ae_map_iff hp.aemeasurable
    (measurableSet_eq_fun hf.measurable hg.measurable)).mp he] with x hx hf'
  exact (ef x hx).symm.trans (hf'.trans (eg x hx))

theorem momentum_criterion (h : Accelerating m b a t) (hp : Continuous (m.pos t))
    (hj : InjOn (m.pos t) b.region) (hm : m.Momentum b c t) :
    ∃ C : ℝ, 0 ≤ C ∧ Tested (probe hp b) (m.forcing b c t) C := by
  have ha : Continuous (a t) := h.acc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨f,hf,ef⟩ := spatial_lift hp hj ha
  have hk := (material_iff hp hf ef).mp ((momentum_iff h).mp hm)
  exact ⟨_,norm_nonneg _,tested_of_moments (le_refl _) hk.2⟩

end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.spatial_lift
#print axioms Kasumi.FreeBoundary.Motion.momentum_iff
#print axioms Kasumi.FreeBoundary.Motion.lift_inner
#print axioms Kasumi.FreeBoundary.Motion.material_iff
#print axioms Kasumi.FreeBoundary.Motion.material_unique
#print axioms Kasumi.FreeBoundary.Motion.momentum_criterion
