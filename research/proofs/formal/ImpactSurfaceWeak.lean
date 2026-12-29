import ImpactSurfaceSheet

/-! Surface work uses the trace of the ambient test, with derivatives in the three graph coordinates. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

def pairing (S : Sheet) (C : Current3) (φ : Scalar) :=
  ∫ y, action C (φ ∘ face (graph S)) y

theorem pullback (g : Graph) {φ : Scalar} (hp : Test φ) :
    ContDiff ℝ 1 (φ ∘ face g) ∧ HasCompactSupport (φ ∘ face g) := by
  refine ⟨hp.smooth.comp (contDiff_pi.mpr ?_),face_support g hp.cpt⟩
  intro k
  by_cases he : k = g.n
  · subst k
    simpa only [face,ins_self] using g.smooth
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
  simpa only [face,ins_other] using (contDiff_apply ℝ ℝ j : ContDiff ℝ 1 (fun y : Vec => y j))

theorem integration (C : Current3) (hc : ∀ j, ContDiff ℝ 1 (C j))
    {φ : Function3} (hp : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    (∫ x, action C φ x) = -∫ x, div C x * φ x := by
  have h₁ (i : Axis) : Integrable (fun x => d i (C i) x * φ x) volume :=
    ((((hc i).continuous_fderiv le_rfl).clm_apply continuous_const).mul hp.continuous).integrable_of_hasCompactSupport
      hk.mul_left
  have h₂ (i : Axis) : Integrable (fun x => C i x * d i φ x) volume :=
    ((hc i).continuous.mul ((hp.continuous_fderiv le_rfl).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ _).mul_left
  have h (i : Axis) : (∫ x, C i x * d i φ x) = -∫ x, d i (C i) x * φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := step i) (f := C i) (g := φ)
      (h₁ i) (h₂ i) (((hc i).continuous.mul hp.continuous).integrable_of_hasCompactSupport
      hk.mul_left)
      ((hc i).differentiable le_rfl) (hp.differentiable le_rfl)
  simp only [action,div,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => h₂ i),integral_finset_sum _ (fun i _ => h₁ i)]
  simp only [h,Finset.sum_neg_distrib]

theorem charge (S : Sheet) {C : Current3} (hc : ∀ j, ContDiff ℝ 1 (C j))
    {φ : Scalar} (hp : Test φ) :
    pairing S C φ = -area (graph S) (div C) φ :=
  integration C hc (pullback _ hp).1 (pullback _ hp).2

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.pullback
#print axioms Kasumi.Impact.Atlas.Surface.integration
#print axioms Kasumi.Impact.Atlas.Surface.charge
