import medium_local
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A common state neighborhood for a compact family of local estimates.
The state space may be infinite-dimensional and need not be locally compact.
Only the label support enters the compactness argument. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {E F Z : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup Z] {x : E} {K : Set Z} {f : E → Z → F}

theorem uniform_lip (hk : IsCompact K)
    (h : ∀ z ∈ K, NearLip (Function.uncurry f) (x,z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 x, ∀ z ∈ K,
      (∀ y ∈ U, ContinuousAt (f y) z) ∧
      ∀ y ∈ U, ∀ w ∈ U, dist (f y z) (f w z) ≤ C * dist y w := by
  refine hk.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, univ, univ_mem, fun _ hz => False.elim hz⟩
  · rintro s t hst ⟨C,hC,U,hU,hf⟩
    exact ⟨C,hC,U,hU,fun z hz => hf z (hst hz)⟩
  · rintro s t ⟨C,hC,U,hU,hf⟩ ⟨D,hD,V,hV,hg⟩
    refine ⟨max C D,le_max_of_le_left hC,U ∩ V,inter_mem hU hV,?_⟩
    rintro z (hz|hz)
    · exact ⟨fun y hy => (hf z hz).1 y hy.1,fun y hy w hw =>
        ((hf z hz).2 y hy.1 w hw.1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
    · exact ⟨fun y hy => (hg z hz).1 y hy.2,fun y hy w hw =>
        ((hg z hz).2 y hy.2 w hw.2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  · intro z hz
    obtain ⟨C,S,hS,hf⟩ := h z hz
    obtain ⟨U,V,hu,hx,hv,hz',hs⟩ := mem_nhds_prod_iff'.mp hS
    refine ⟨V,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hz'),C,C.2,U,hu.mem_nhds hx,?_⟩
    intro a ha
    constructor
    · intro y hy
      have hc : ContinuousAt (Function.uncurry f) (y,a) :=
        hf.continuousOn.continuousAt (mem_of_superset
          (prod_mem_nhds (hu.mem_nhds hy) (hv.mem_nhds ha)) hs)
      exact hc.comp (show ContinuousAt (fun b => (y,b)) a from
        (continuous_const.prodMk continuous_id).continuousAt)
    · intro y hy w hw
      have ht := lipschitzOnWith_iff_dist_le_mul.mp hf (y,a) (hs ⟨hy,ha⟩)
        (w,a) (hs ⟨hw,ha⟩)
      simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Function.uncurry_apply_pair] using ht

variable [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]

theorem integral_lip [NormedSpace ℝ F] [CompleteSpace F] (hk : IsCompact K)
    (hs : ∀ᵐ z ∂μ, z ∈ K) (h : ∀ z ∈ K, NearLip (Function.uncurry f) (x,z)) :
    NearLip (fun y => ∫ z, f y z ∂μ) x := by
  obtain ⟨C,hC,U,hU,hf⟩ := uniform_lip hk h
  have hi (y : E) (hy : y ∈ U) : Integrable (f y) μ := by
    have hc : ContinuousOn (f y) K := fun z hz => ((hf z hz).1 y hy).continuousWithinAt
    have ho : IntegrableOn (f y) K μ := hc.integrableOn_compact hk
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at ho
  refine ⟨⟨C * μ.real univ,mul_nonneg hC measureReal_nonneg⟩,U,hU,
    lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro y hy w hw
  change dist (∫ z, f y z ∂μ) (∫ z, f w z ∂μ) ≤ C * μ.real univ * dist y w
  rw [dist_eq_norm,← integral_sub (hi y hy) (hi w hw),mul_right_comm]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hs] with z hz
  rw [← dist_eq_norm]
  exact (hf z hz).2 y hy w hw

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.uniform_lip
#print axioms Kasumi.FreeBoundary.Medium.integral_lip
