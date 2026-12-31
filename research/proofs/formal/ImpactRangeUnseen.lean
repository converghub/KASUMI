import ImpactRangeGerms

/-! The measurable complement of the closed sample set is tested by smooth gates. Any Borel measure for which the original positive profile is integrable is allowed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}


def mass (μ : Measure ℝ) (S : Set ℝ) (f : Profile) :=
  ∫ x in closure S, f.u x ∂μ

theorem finite_mass (hf : Integrable f.u μ) :
    mass μ S f + ∫ x in (closure S)ᶜ, f.u x ∂μ = ∫ x, f.u x ∂μ :=
  integral_add_compl isClosed_closure.measurableSet hf

theorem mass_fixed (hp : Preserves S f g) : mass μ S g = mass μ S f :=
  setIntegral_congr_fun isClosed_closure.measurableSet (on_closure hp)

theorem strict_mass (hf : Integrable f.u μ) (hm : 0 < μ (closure S)ᶜ) :
    mass μ S f < ∫ x, f.u x ∂μ := by
  have hp : Function.support f.u = univ :=
    eq_univ_of_forall (fun x => (f.pos x).ne')
  rw [←finite_mass (S:=S) hf,lt_add_iff_pos_right]
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun x => (f.pos x).le))
    hf.integrableOn,hp,Measure.restrict_apply_univ]
  exact hm

theorem full_mass (hf : Integrable f.u μ) (hm : μ (closure S)ᶜ = 0) :
    mass μ S f = ∫ x, f.u x ∂μ := by
  rw [←finite_mass (S:=S) hf,Measure.restrict_eq_zero.mpr hm,integral_zero_measure,add_zero]

variable (b : Gate S)

def remaining (μ : Measure ℝ) (f : Profile) (n : ℕ) := ∫ x, f.u x * mask b n x ∂μ

theorem remaining_smooth (f : Profile) (n : ℕ) :
    ContDiff ℝ 2 (fun x => f.u x * mask b n x) := f.smooth.mul (mask_smooth b n)

theorem remaining_bound (f : Profile) (n : ℕ) (x : ℝ) :
    ‖f.u x * mask b n x‖ ≤ f.u x := by
  have h₀ : 0 ≤ mask b n x := Real.smoothTransition.nonneg _
  have h₁ : mask b n x ≤ 1 := Real.smoothTransition.le_one _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (f.pos x).le h₀)]
  exact mul_le_of_le_one_right (f.pos x).le h₁

theorem remaining_integrable (hf : Integrable f.u μ) (n : ℕ) :
    Integrable (fun x => f.u x * mask b n x) μ :=
  hf.mono' (remaining_smooth b f n).continuous.aestronglyMeasurable
    (Eventually.of_forall (remaining_bound b f n))

theorem remaining_limit (hf : Integrable f.u μ) :
    Tendsto (remaining b μ f) atTop (𝓝 (∫ x in (closure S)ᶜ, f.u x ∂μ)) := by
  rw [←integral_indicator isClosed_closure.measurableSet.compl]
  refine tendsto_integral_of_dominated_convergence f.u
    (fun n => (remaining_smooth b f n).continuous.aestronglyMeasurable) hf
    (fun n => Eventually.of_forall (remaining_bound b f n)) ?_
  refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [mask_limit b x] with n hn
  rw [hn]
  by_cases hx : x ∈ (closure S)ᶜ <;> simp [hx]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.finite_mass
#print axioms Kasumi.Impact.Atlas.Realization.mass_fixed
#print axioms Kasumi.Impact.Atlas.Realization.strict_mass
#print axioms Kasumi.Impact.Atlas.Realization.full_mass
#print axioms Kasumi.Impact.Atlas.Realization.remaining_smooth
#print axioms Kasumi.Impact.Atlas.Realization.remaining_bound
#print axioms Kasumi.Impact.Atlas.Realization.remaining_integrable
#print axioms Kasumi.Impact.Atlas.Realization.remaining_limit
