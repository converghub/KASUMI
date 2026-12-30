import ImpactAtlasKernel
import ImpactWedgeTrace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The source is tested also on compactly supported Borel restrictions.
This keeps the trace on a later clipping face unambiguous. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

abbrev Source := Scalar → ℝ

def Stable (S : Source) := ∀ (g : Graph) (s : ℝ) (φ : Scalar), Nice φ →
  HasCompactSupport φ → Tendsto (fun n => S (cut g s n * φ)) atTop
    (𝓝 (S ((side g s).indicator φ)))

def volumeTerm (f : Scalar) (φ : Scalar) := ∫ x, f x * φ x
def area (g : Graph) (f : Vec → ℝ) (φ : Scalar) := ∫ y, f y * φ (face g y)

structure Weak (C : Current) (S : Source) : Prop where
  coeff : ∀ k, Nice (C k)
  source : Stable S
  equation : ∀ φ, Test φ → (∫ x, Wedge.work φ C x) + S φ = 0

theorem clip_integral {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (g : Graph) (s : ℝ) {u : Y → X} (hu : Measurable u)
    {f v : Y → ℝ} (h : Integrable (fun x => f x * v x) μ) :
    Tendsto (fun n => ∫ x, f x * (cut g s n (u x) * v x) ∂μ) atTop
      (𝓝 (∫ x, f x * (side g s).indicator (fun _ => v x) (u x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x * v x‖) ?_ h.norm ?_ ?_
  · intro n
    simp_rw [mul_left_comm (f _) (cut g s n _)]
    exact (((cut_smooth g s n).continuous.measurable.comp hu).aestronglyMeasurable.mul
      h.aestronglyMeasurable)
  · refine fun n => Eventually.of_forall fun x => ?_
    rw [mul_left_comm,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_range g s n _)
  exact Eventually.of_forall fun x => (cut_limit g s (u x) (v x)).const_mul _

theorem volume_stable {f : Scalar} (hf : Nice f) : Stable (volumeTerm f) := by
  intro g s φ hp hc
  have hi : Integrable (fun x => f x * φ x) volume := (hf.mul hp).integrable hc.mul_left
  simpa only [volumeTerm,indicator_apply,id] using clip_integral volume g s measurable_id hi

theorem area_stable (p : Graph) {f : Vec → ℝ} (hf : Nice f) : Stable (area p f) := by
  intro g s φ hp hc
  have hi : Integrable (fun y => f y * φ (face p y)) volume :=
    (hf.mul (hp.comp (face_cont p))).integrable (face_support p hc).mul_left
  simpa only [area,indicator_apply] using clip_integral volume g s (face_cont p).measurable hi

theorem work_integrable {C : Current} {φ : Scalar} (hc : ∀ k, Nice (C k)) (hp : Test φ) :
    Integrable (Wedge.work φ C) volume :=
  integrable_finset_sum _ (fun i _ => ((hc i).mul
    (nice ((hp.smooth.continuous_fderiv le_rfl).clm_apply continuous_const))).integrable
      (hp.cpt.fderiv_apply ℝ (basis i)).mul_left)

theorem divergence_cont {C : Current} (hc : ∀ k, ContDiff ℝ 1 (C k)) :
    Continuous (divergence C) :=
  continuous_finset_sum _ fun i _ =>
    ((hc i).continuous_fderiv le_rfl).clm_apply continuous_const

theorem classical_current {C : Current} (hc : ∀ k, ContDiff ℝ 1 (C k)) :
    Weak C (volumeTerm (divergence C)) := by
  refine ⟨fun k => nice (hc k).continuous,volume_stable (nice (divergence_cont hc)),?_⟩
  intro φ hp
  have h₁ (i : Slot) : Integrable (fun x => dx i (C i) x * φ x) volume :=
    ((((hc i).continuous_fderiv le_rfl).clm_apply continuous_const).mul hp.smooth.continuous).integrable_of_hasCompactSupport
      hp.cpt.mul_left
  have h₂ (i : Slot) : Integrable (fun x => C i x * dx i φ x) volume :=
    ((hc i).continuous.mul ((hp.smooth.continuous_fderiv le_rfl).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hp.cpt.fderiv_apply ℝ _).mul_left
  have h (i : Slot) : (∫ x, C i x * dx i φ x) = -∫ x, dx i (C i) x * φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := basis i) (f := C i) (g := φ)
      (h₁ i) (h₂ i) (((hc i).continuous.mul hp.smooth.continuous).integrable_of_hasCompactSupport
      hp.cpt.mul_left)
      ((hc i).differentiable le_rfl) (hp.smooth.differentiable le_rfl)
  simp only [Wedge.work,volumeTerm,divergence,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => h₂ i),integral_finset_sum _ (fun i _ => h₁ i)]
  simp only [h,Finset.sum_neg_distrib,neg_add_cancel]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.clip_integral
#print axioms Kasumi.Impact.Atlas.volume_stable
#print axioms Kasumi.Impact.Atlas.area_stable
#print axioms Kasumi.Impact.Atlas.work_integrable
#print axioms Kasumi.Impact.Atlas.divergence_cont
#print axioms Kasumi.Impact.Atlas.classical_current
