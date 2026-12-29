import ImpactMeasureDirection

/-! Control on the unit sphere suffices. The parameter t = 0 removes the upper curvature restriction. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

variable [FiniteDimensional ℝ E]

theorem direction (hf : TightAt t K f p) {v : E} (hv : v ≠ 0) :
    0 < d2 f p v ∧ t * d2 f p v < ‖v‖^2 := by
  unfold d2
  rw [←prox_hessian_apply hf.1.smooth]
  exact ⟨prox_pos hf.1 hv,prox_upper hf hv⟩

theorem unit_check (hf : ContDiffAt ℝ (⊤ : ℕ∞) f p) (hg : fderiv ℝ f p ∈ K)
    (hd : ∀ v : E, ‖v‖ = 1 → 0 < d2 f p v ∧ t*d2 f p v < 1) :
    TightAt t K f p := by
  have e (x v : E) (s : ℝ) (he : line x v s = p) (hv : v ≠ 0) :
      let u := deriv (deriv (fun a => f (line x v a))) s
      0 < u ∧ t*u < ‖v‖^2 := by
    dsimp only
    rw [prox_line_second hf he,prox_hessian_apply hf]
    have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hu : ‖(‖v‖)⁻¹ • v‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),inv_mul_cancel₀ h]
    have H := hd _ hu
    rw [d2_scale,inv_pow,←div_eq_inv_mul,←mul_div_assoc] at H
    have hp := sq_pos_of_ne_zero h
    exact ⟨by simpa only [zero_mul] using (lt_div_iff₀ hp).mp H.1,
      ((div_lt_iff₀ hp).mp H.2).trans_eq (one_mul _)⟩
  exact ⟨⟨hf,hg,fun x v s he hv => (e x v s he hv).1⟩,fun x v s he hv => (e x v s he hv).2⟩

omit [FiniteDimensional ℝ E] in
theorem unconstrained : TightAt 0 K f p ↔ GoodAt K f p := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro x v s _ hv
  rw [zero_mul]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.direction
#print axioms Kasumi.Impact.Envelope.Observation.unit_check
#print axioms Kasumi.Impact.Envelope.Observation.unconstrained
