import ImpactDiffuseFrontShearTraces

/-!
An exact inverse within the two-mode family. Any continuous signed incoming vorticity,
arbitrary C¹ tangential velocity on the plane and a single value of the shear strain specify a
unique wave pair. There is no global bound required of the primitive.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (V : Signal) {Ω : ℝ → ℝ} (hΩ : Continuous Ω) (b A : ℝ)

def integralSignal (f : ℝ → ℝ) (b A t : ℝ) := A + ∫ u in b..t, f u

theorem integral_rate {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (integralSignal f b A) (f t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add _

theorem integral_regular {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 1 (integralSignal f b A) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (integral_rate b A hf t).differentiableAt,?_⟩
  rwa [show deriv (integralSignal f b A) = f from
    funext fun t => (integral_rate b A hf t).deriv]

def strainRate (Ω : ℝ → ℝ) (t : ℝ) :=
  ((D.m^2-D.k)*Ω t-D.m*deriv V.value t)/D.k

include hΩ in
theorem strain_continuous : Continuous (strainRate D V Ω) :=
  ((continuous_const.mul hΩ).sub
    (continuous_const.mul (V.regular.continuous_deriv le_rfl))).div_const _

def strain (hΩ : Continuous Ω) : Signal :=
  ⟨integralSignal (strainRate D V Ω) b A,integral_regular b A (strain_continuous D V hΩ)⟩

def solve (hΩ : Continuous Ω) := compose D (strain D V b A hΩ) V

def Prescribed (Ω : ℝ → ℝ) (b A : ℝ) :=
  incident D P = Ω ∧ frontVelocity D P = V.value ∧ frontTilt P b = A

theorem realization : Prescribed D (solve D V b A hΩ) V Ω b A := by
  rw [Prescribed,solve,compose_velocity,compose_tilt]
  refine ⟨?_,rfl,by simp [strain,integralSignal]⟩
  funext t
  apply mul_left_cancel₀ (sub_pos.mpr D.shear).ne'
  rw [trace_ode,compose_tilt,compose_velocity]
  have hr : deriv (strain D V b A hΩ).value t = strainRate D V Ω t :=
    (integral_rate b A (strain_continuous D V hΩ) t).deriv
  rw [hr,strainRate,mul_div_cancel₀ _ D.k_pos.ne',sub_add_cancel]

theorem unique_signals {Q : Waves} (hp : Prescribed D P V Ω b A)
    (hq : Prescribed D Q V Ω b A) : P = Q := by
  have hv := hp.2.1.trans hq.2.1.symm
  have hf := (frontTilt_smooth P).differentiable le_rfl
  have hg := (frontTilt_smooth Q).differentiable le_rfl
  have he (s : ℝ) : deriv (fun u => frontTilt P u - frontTilt Q u) s = 0 := by
    rw [((hf s).hasDerivAt.sub (hg s).hasDerivAt).deriv,sub_eq_zero]
    have hu := trace_ode D P s
    rw [hv,hp.1,←hq.1,trace_ode] at hu
    exact mul_left_cancel₀ D.k_pos.ne' (add_right_cancel hu.symm)
  apply traces_injective D P _ hv
  funext s
  have h := is_const_of_deriv_eq_zero (hf.sub hg) he s b
  change frontTilt P s - frontTilt Q s = frontTilt P b - frontTilt Q b at h
  rw [hp.2.2,hq.2.2,sub_self] at h
  exact sub_eq_zero.mp h

include hΩ in
theorem inverse : ∃! Q, Prescribed D Q V Ω b A :=
  ⟨_,realization D V hΩ b A,fun Q h => unique_signals D Q V b A h (realization D V hΩ b A)⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.integral_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.integral_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.strain_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.realization
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.unique_signals
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.inverse
