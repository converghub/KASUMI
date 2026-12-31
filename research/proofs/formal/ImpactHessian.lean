import ImpactHessianLoss
import ImpactHessianLocal

/-! Local strict bounds, including a uniform margin on a convex open
neighborhood of a compact convex body, do not ensure extendibility. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Set

theorem hessian_no_physical_extension :
    ¬ ∃ g : Plane → ℝ, ContDiffOn ℝ 2 g positive ∧ ConvexOn ℝ positive g ∧
      (∀ (z v : Plane) (s : ℝ), line z v s ∈ positive → v ≠ 0 →
        deriv (deriv (fun a => g (line z v a))) s ≤ ‖v‖ ^ 2) ∧
      EqOn g hessianExample hessianBox := by
  rintro ⟨g, hg, hc, hu, he⟩
  obtain ⟨s, _, hs, hl⟩ := hessian_curvature_loss hg hc he
  linarith only [hl, hu _ _ s hs.1 hessian_probe_ne,
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hessian_probe_ne)]

theorem hessian_no_lipschitz_extension :
    ¬ ∃ g : Plane → ℝ, DifferentiableOn ℝ g positive ∧ ConvexOn ℝ positive g ∧
      LipschitzOnWith 1 (fderiv ℝ g) positive ∧ EqOn g hessianExample hessianBox := by
  rintro ⟨g, hg, hc, hl, he⟩
  have h := hessian_gradient_loss hg hc he hl
  norm_num at h

theorem hessian_counterexample :
    ∃ (S U : Set Plane) (f : Plane → ℝ), IsCompact S ∧ Convex ℝ S ∧
      (interior S).Nonempty ∧ S ⊆ U ∧ IsOpen U ∧ Convex ℝ U ∧ U ⊆ positive ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ StrictConvexOn ℝ U f ∧
      (∀ p ∈ U, TightAt 1 cone f p) ∧
      LipschitzOnWith (124 / 125) (fderiv ℝ f) U ∧
      (¬ ∃ g : Plane → ℝ, ContDiff ℝ 2 g ∧ ConvexOn ℝ univ g ∧
        (∀ (z v : Plane), v ≠ 0 → ∀ s, deriv (deriv (fun a => g (line z v a))) s ≤ ‖v‖ ^ 2) ∧
        EqOn g f S) ∧
      (¬ ∃ g : Plane → ℝ, DifferentiableOn ℝ g positive ∧ ConvexOn ℝ positive g ∧
        LipschitzOnWith 1 (fderiv ℝ g) positive ∧ EqOn g f S) :=
  ⟨hessianBox, hessianPatch, hessianExample, hessian_box_compact, hessian_box_convex,
    hessian_box_interior, hessian_box_subset, hessian_patch_open, hessian_patch_convex,
    hessian_patch_positive, hessian_smooth, hessian_patch_strict, fun _ hp => hessian_tight hp,
    hessian_patch_lipschitz, hessian_no_c2_extension, hessian_no_lipschitz_extension⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.hessian_no_physical_extension
#print axioms Kasumi.Impact.Envelope.hessian_no_lipschitz_extension
#print axioms Kasumi.Impact.Envelope.hessian_counterexample
