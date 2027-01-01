import medium_stress
import free_body
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrated stress and stored energy. The deformation determinant must
be positive only on the compact reference region. Pressure and shear act
through different measures on that same region. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material Set Metric Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Kernel H) (b : Body)

def stored (q : H) : ℝ :=
  (∫ x, density L 0 b.pressure q x ∂b.vol) + ∫ x, density L 1 0 q x ∂b.shear

def stress (q : H) : H :=
  (∫ x, reaction L 0 b.pressure q x ∂b.vol) + ∫ x, reaction L 1 0 q x ∂b.shear

def work (q v : H) : ℝ :=
  (∫ x, contract (piola L 0 b.pressure q x) (spatial (displ L v) x) ∂b.vol) +
    ∫ x, contract (piola L 1 0 q x) (spatial (displ L v) x) ∂b.shear

theorem stored_nonneg {q : H} (hq : q ∈ Good L b.region) : 0 ≤ stored L b q :=
  add_nonneg
    (integral_nonneg_of_ae (b.vol_inside.mono fun x hx =>
      density_nonnegative 0 b.pressure le_rfl b.positive.le (hq x hx)))
    (integral_nonneg_of_ae (b.shear_inside.mono fun x hx =>
      density_nonnegative 1 0 zero_le_one le_rfl (hq x hx)))

theorem stored_lip {q : H} (hq : q ∈ Good L b.region) : NearLip (stored L b) q := by
  have h (k p : ℝ) (x : Vec) (hx : x ∈ b.region) :
      NearLip (Function.uncurry (density L k p)) (q,x) := smooth_lip (smooth_density k p (hq x hx))
  exact (integral_lip b.compact b.vol_inside (h 0 b.pressure)).add
    (integral_lip b.compact b.shear_inside (h 1 0))

variable [CompleteSpace H]

theorem stress_lip {q : H} (hq : q ∈ Good L b.region) : NearLip (stress L b) q := by
  have h (k p : ℝ) (x : Vec) (hx : x ∈ b.region) :
      NearLip (Function.uncurry (reaction L k p)) (q,x) := smooth_lip (smooth_reaction k p (hq x hx))
  exact (integral_lip b.compact b.vol_inside (h 0 b.pressure)).add
    (integral_lip b.compact b.shear_inside (h 1 0))

theorem integrated_reaction {q : H} (hq : q ∈ Good L b.region) (v : H) (k p : ℝ)
    {μ : Measure Vec} [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ b.region) :
    ⟪∫ x, reaction L k p q x ∂μ,v⟫ = ∫ x, ⟪reaction L k p q x,v⟫ ∂μ := by
  have hc : ContinuousOn (reaction L k p q) b.region := by
    intro x hx
    exact ((smooth_reaction (L := L) (z := (q,x)) k p (hq x hx)).continuousAt.comp
      (show ContinuousAt (fun z => (q,z)) x from
        (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have hi : IntegrableOn (reaction L k p q) b.region μ := hc.integrableOn_compact b.compact
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
  have he : (∫ x, ⟪v,reaction L k p q x⟫ ∂μ) = ⟪v,∫ x, reaction L k p q x ∂μ⟫ :=
    (innerSL ℝ v).integral_comp_comm hi
  simpa only [real_inner_comm v] using he.symm

theorem stress_work {q : H} (hq : q ∈ Good L b.region) (v : H) :
    ⟪stress L b q,v⟫ = work L b q v := by
  rw [stress,inner_add_left,integrated_reaction L b hq v _ _ b.vol_inside,
    integrated_reaction L b hq v _ _ b.shear_inside]
  simp only [reaction_work,work]

/-- Domination is local in time and uniform over the compact material region.
No extension preserving the deformation determinant outside that region is used. -/
theorem integrated_rate {q v : ℝ → H} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, q s ∈ Good L b.region ∧ HasDerivAt q (v s) s ∧ ContinuousAt v s)
    (k p : ℝ) {μ : Measure Vec} [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ b.region) :
    HasDerivAt (fun s => ∫ x, density L k p (q s) x ∂μ)
      ⟪∫ x, reaction L k p (q t) x ∂μ,v t⟫ t := by
  rw [integrated_reaction L b h.self_of_nhds.1 _ _ _ hs]
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let F := fun s => density L k p (q s)
  let D := fun s x => ⟪reaction L k p (q s) x,v s⟫
  have hi {f : Vec → ℝ} (hc : ContinuousOn f b.region) : Integrable f μ := by
    have ht : IntegrableOn f b.region μ := hc.integrableOn_compact b.compact
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at ht
  have hf (s : ℝ) (hg : q s ∈ Good L b.region) : Integrable (F s) μ := by
    refine hi ?_
    intro x hx
    exact ((smooth_density (L := L) (z := (q s,x)) k p (hg x hx)).continuousAt.comp
      (show ContinuousAt (fun z => (q s,z)) x from
        (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have hd (z : ℝ × Vec) (hz : z ∈ closedBall t r ×ˢ b.region) :
      ContinuousAt (Function.uncurry D) z := by
    obtain ⟨hg,hq,hv⟩ := he hz.1
    have hc : ContinuousAt (fun w : ℝ × Vec => (q w.1,w.2)) z :=
      (hq.continuousAt.comp continuous_fst.continuousAt).prodMk_nhds continuous_snd.continuousAt
    exact ((smooth_reaction (L := L) (z := (q z.1,z.2)) k p (hg _ hz.2)).continuousAt.comp
      (f := fun w : ℝ × Vec => (q w.1,w.2)) hc).inner
      (hv.comp continuous_fst.continuousAt)
  have hiD : Integrable (D t) μ := by
    refine hi ?_
    intro x hx
    exact ((hd (t,x) ⟨mem_closedBall_self hr.le,hx⟩).comp
      (show ContinuousAt (fun z => (t,z)) x from
        (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall t r).prod b.compact).exists_bound_of_continuousOn
    (f := Function.uncurry D) (fun z hz => (hd z hz).continuousWithinAt)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (x₀ := t) hr (h.mono fun s hh => (hf s hh.1).aestronglyMeasurable)
    (hf t h.self_of_nhds.1) hiD.aestronglyMeasurable ?_ (integrable_const M) ?_).2
  · exact hs.mono fun x hx s hsr => hM (s,x) ⟨ball_subset_closedBall hsr,hx⟩
  · refine hs.mono fun x hx s hsr => ?_
    obtain ⟨hg,hq,_⟩ := he (ball_subset_closedBall hsr)
    exact density_rate L k p hq (hg x hx)

theorem stored_rate {q v : ℝ → H} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, q s ∈ Good L b.region ∧ HasDerivAt q (v s) s ∧ ContinuousAt v s) :
    HasDerivAt (fun s => stored L b (q s)) ⟪stress L b (q t),v t⟫ t := by
  rw [stress,inner_add_left]
  exact (integrated_rate L b h 0 b.pressure b.vol_inside).add
    (integrated_rate L b h 1 0 b.shear_inside)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.stored_nonneg
#print axioms Kasumi.FreeBoundary.Medium.stored_lip
#print axioms Kasumi.FreeBoundary.Medium.stress_lip
#print axioms Kasumi.FreeBoundary.Medium.integrated_reaction
#print axioms Kasumi.FreeBoundary.Medium.stress_work
#print axioms Kasumi.FreeBoundary.Medium.integrated_rate
#print axioms Kasumi.FreeBoundary.Medium.stored_rate
