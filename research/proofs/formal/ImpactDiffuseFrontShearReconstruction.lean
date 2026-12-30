import ImpactDiffuseFrontShearHistory
import ImpactDiffuseFrontShearPrescription

/-!
Replace the through-flux in the inverse problem by an oriented integral of the actual
potential-vorticity source. Any continuous incoming vorticity and any C¹ history initialized
at zero are independently realizable. One transverse velocity and strain reading at the
initial time remove the two integration constants.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

variable (D : Regime) (P : Waves) (Ω : ℝ → ℝ) (H : Signal)
variable (b a c d e K V : ℝ)

def Data :=
  (∀ x, OnPlane D x → curl (body D P false) x 1 = Ω (x 0)) ∧
  history D P b a c d e = H.value ∧
  ∀ x, OnPlane D x → x 0 = b →
    (body D P false).F x 2 0 = K ∧ (body D P false).v x 2 = V

def extracted (t : ℝ) := deriv H.value t / aperture D a c d e

theorem extracted_continuous : Continuous (extracted D H a c d e) :=
  (H.regular.continuous_deriv le_rfl).div_const _

theorem history_differentiable (ha : a ≤ c) (hd : d ≤ e) :
    Differentiable ℝ (history D P b a c d e) := by
  rw [show history D P b a c d e = _ from
    funext (fun u => history_formula D _ b a c d e u ha hd)]
  exact (((frontVelocity_smooth D P).differentiable le_rfl).sub_const _).mul_const _

theorem reconstruction_iff (ha : a < c) (hd : d < e) (hb : H.value b = 0) :
    Data D P Ω H b a c d e K V ↔ Targets D P Ω (extracted D H a c d e) b K V := by
  constructor
  · rintro ⟨hΩ,he,hv⟩
    refine ⟨fun x hx => ⟨hΩ x hx,?_⟩,hv⟩
    rw [extracted,←he,history_flux D P _ _ _ _ _ ha hd false x hx]
  rintro ⟨h,hv⟩
  refine ⟨fun x hx => (h x hx).1,?_,hv⟩
  have hd₁ := history_differentiable D P b a c d e ha.le hd.le
  have hd₂ := H.regular.differentiable le_rfl
  have hz (u : ℝ) : deriv (fun t => history D P b a c d e t - H.value t) u = 0 := by
    let z : X := ![u,D.speed*u,0,0]
    have he := (h z rfl).2
    rw [←history_flux D P b a c d e ha hd false z rfl,extracted,
      div_left_inj' (aperture_pos D _ _ _ _ ha hd).ne'] at he
    rw [((hd₁ u).hasDerivAt.sub (hd₂ u).hasDerivAt).deriv,sub_eq_zero]
    exact he
  funext t
  have he := is_const_of_deriv_eq_zero (hd₁.sub hd₂) hz t b
  change history D P b a c d e t - H.value t =
    history D P b a c d e b - H.value b at he
  rw [hb,history_formula D P _ _ _ _ _ b ha.le hd.le,sub_self,zero_mul,sub_zero] at he
  exact sub_eq_zero.mp he

theorem reconstruct (hΩ : Continuous Ω) (ha : a < c) (hd : d < e) (hb : H.value b = 0) :
    ∃! Q, Data D Q Ω H b a c d e K V := by
  simp only [reconstruction_iff D _ _ _ _ _ _ _ _ _ _ ha hd hb]
  exact inverse_flux D Ω _ b K V hΩ (extracted_continuous D H a c d e)

theorem pulse_integral (t : ℝ) (ht : b < t) (ha : a < c) (hd : d < e) (β Ω ε : ℝ)
    (he : 0 < ε) (ho : Ω ≠ 0) :
    0 < Ω * ∫ y in box b t a c d e, potentialSource D (passing D β Ω ε) y := by
  have h := history_passing D b a c d e ha hd β Ω ε he ho ht
  dsimp only at h
  rw [history_formula D _ _ _ _ _ _ b ha.le hd.le,sub_self,zero_mul,mul_zero,
    history,if_pos ht.le] at h
  exact h

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.extracted_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.history_differentiable
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reconstruction_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.reconstruct
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_integral
