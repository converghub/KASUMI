import medium_map
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The reference mass contributes to inertia through all three velocity
components. The additional Hilbert inner product provides coercivity even
when the velocity evaluations have a common nullspace. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (L : Kernel H) (b : Body)

def massForm (v w : H) : ℝ :=
  ⟪v,w⟫ + ∫ x, (∑ i, displ L v x i * displ L w x i) ∂b.mass

theorem mass_energy (v : H) :
    massForm L b v v / 2 = ‖v‖^2 / 2 + ∫ x, sq (displ L v x) ∂b.mass := by
  rw [massForm, real_inner_self_eq_norm_sq, add_div]
  unfold sq pair
  rw [integral_div]

theorem mass_symm (v w : H) : massForm L b v w = massForm L b w v := by
  unfold massForm
  rw [real_inner_comm w]
  simp_rw [mul_comm (displ L v _ _)]

theorem mass_lower (v : H) : ‖v‖^2 ≤ massForm L b v v := by
  rw [massForm, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- A continuous operator-valued density, to integrate once in operator norm. -/
def gramDensity (x : Vec) : H →L[ℝ] H →L[ℝ] ℝ :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ H (H →L[ℝ] ℝ)
    (innerSL ℝ (L.e i x)) (innerSL ℝ (L.e i x))

theorem continuous_density : Continuous (gramDensity L) := by
  unfold gramDensity
  apply continuous_finset_sum
  intro i _
  have h := (innerSL ℝ (E := H)).continuous.comp (L.smooth i).continuous
  exact ((ContinuousLinearMap.smulRightL ℝ H (H →L[ℝ] ℝ)).continuous.comp h).clm_apply h

theorem density_apply (x : Vec) (v w : H) :
    gramDensity L x v w = ∑ i, displ L v x i * displ L w x i := by
  simp only [gramDensity, ContinuousLinearMap.sum_apply]
  rfl

def hilbertPair : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ

theorem mass_integrable {E : Type} [NormedAddCommGroup E] {f : Vec → E}
    (h : Continuous f) : Integrable f b.mass := by
  have hi : IntegrableOn f b.region b.mass := h.continuousOn.integrableOn_compact b.compact
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem b.mass_inside] at hi

def massOp : H →L[ℝ] H →L[ℝ] ℝ :=
  hilbertPair + ∫ x, gramDensity L x ∂b.mass

theorem massOp_apply (v w : H) : massOp L b v w = massForm L b v w := by
  have hi := mass_integrable b (f := gramDensity L) (continuous_density L)
  have hv := mass_integrable b (f := fun x => gramDensity L x v)
    ((continuous_density L).clm_apply continuous_const)
  rw [massOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.integral_apply hv]
  simp_rw [density_apply]
  rfl

theorem mass_coercive : IsCoercive (massOp L b) := by
  refine ⟨1, one_pos, fun v => ?_⟩
  rw [one_mul, ← pow_two, massOp_apply]
  exact mass_lower L b v

variable [CompleteSpace H]

def inverseMass : H →L[ℝ] H :=
  (mass_coercive L b).continuousLinearEquivOfBilin.symm.toContinuousLinearMap

theorem inverse_work (z w : H) : massForm L b (inverseMass L b z) w = ⟪z,w⟫ := by
  rw [← massOp_apply, ← (mass_coercive L b).continuousLinearEquivOfBilin_apply]
  simp [inverseMass]

theorem inverse_unique {v z : H} (h : ∀ w, massForm L b v w = ⟪z,w⟫) :
    v = inverseMass L b z := by
  have he : z = (mass_coercive L b).continuousLinearEquivOfBilin v :=
    (mass_coercive L b).unique_continuousLinearEquivOfBilin fun w =>
      (h w).symm.trans (massOp_apply L b v w).symm
  rw [he]
  simp [inverseMass]

theorem inverse_bound (z : H) : ‖inverseMass L b z‖ ≤ ‖z‖ := by
  by_cases h : inverseMass L b z = 0
  · simp [h]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [← pow_two]
  exact (mass_lower L b _).trans ((inverse_work L b z _).le.trans (real_inner_le_norm _ _))

omit [CompleteSpace H] in
theorem mass_rate {v : ℝ → H} {t : ℝ} {a : H} (h : HasDerivAt v a t) :
    HasDerivAt (fun s => massForm L b (v s) (v s) / 2) (massForm L b a (v t)) t := by
  have hd := ((((massOp L b).hasFDerivAt.comp_hasDerivAt t h).clm_apply h).div_const 2)
  simpa only [Function.comp_apply, massOp_apply, mass_symm L b (v t) a,
    add_self_div_two] using hd

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.mass_energy
#print axioms Kasumi.FreeBoundary.Medium.mass_symm
#print axioms Kasumi.FreeBoundary.Medium.mass_lower
#print axioms Kasumi.FreeBoundary.Medium.continuous_density
#print axioms Kasumi.FreeBoundary.Medium.density_apply
#print axioms Kasumi.FreeBoundary.Medium.mass_integrable
#print axioms Kasumi.FreeBoundary.Medium.massOp_apply
#print axioms Kasumi.FreeBoundary.Medium.mass_coercive
#print axioms Kasumi.FreeBoundary.Medium.inverse_work
#print axioms Kasumi.FreeBoundary.Medium.inverse_unique
#print axioms Kasumi.FreeBoundary.Medium.inverse_bound
#print axioms Kasumi.FreeBoundary.Medium.mass_rate
