import ImpactMeasurePopulation
import ImpactMeasureProbe

/-! Contrasts that vanish for every smooth hidden variation are precisely the balanced signed populations. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

open MeasureTheory
variable {ι : Type*} [MeasurableSpace E] [BorelSpace E]
variable (M : ι → Measure E) [∀ i, IsFiniteMeasure (M i)]

variable [Fintype ι]
variable (w : ι → ℝ)

theorem balanced_test (h : Balanced M w D) (hg : Probe D g) :
    ∑ i, w i * moment M g i = 0 := by
  have z (x : E) (hx : x ∉ D) : g x = 0 :=
    (not_mem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport g from fun ht =>
      hx (hg.2.2 ht))).eq_of_nhds
  rw [dot_moment M w (fun _ => integrable hg),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero z (μ := halfPopulation M w),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero z (μ := halfPopulation M (-w))]
  rw [show (halfPopulation M w).restrict D = _ from h,sub_self]

variable [FiniteDimensional ℝ E]

theorem annihilate (hD : IsOpen D) :
    (∀ g, Probe D g → ∑ i, w i * moment M g i = 0) ↔ Balanced M w D := by
  refine ⟨fun h => ?_, fun h _ hg => balanced_test M w h hg⟩
  haveI := finite_population M w
  haveI := finite_population M (-w)
  apply match_patch hD
  intro g hg
  exact sub_eq_zero.mp ((dot_moment M w (fun _ => integrable hg)).symm.trans (h g hg))

def Allowed (D : Set E) (v : ι → ℝ) :=
  ∀ w : ι → ℝ, Balanced M w D → ∑ i, w i * v i = 0

theorem synthesize (hD : IsOpen D) {v : ι → ℝ} :
    Allowed M D v ↔ ∃ g, Probe D g ∧ moment M g = v := by
  refine ⟨fun h => ?_,?_⟩
  · suffices v ∈ LinearMap.range (sense M D) by
      obtain ⟨g,hg⟩ := this
      exact ⟨g.val,g.property,hg⟩
    rw [←Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    rw [decomposition]
    apply h
    apply (annihilate M _ hD).mp
    intro g hg
    rw [←decomposition]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨⟨g,hg⟩,rfl⟩
  · rintro ⟨g,hg,rfl⟩ w hw
    exact balanced_test M w hw hg

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.balanced_test
#print axioms Kasumi.Impact.Envelope.Observation.annihilate
#print axioms Kasumi.Impact.Envelope.Observation.synthesize
