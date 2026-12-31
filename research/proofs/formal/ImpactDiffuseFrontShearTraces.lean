import ImpactDiffuseFrontShearVorticity

/-!
The two wave profiles are equivalent to prescribing the tangential velocity and shear strain
on the shock. The incoming vorticity is determined by a fixed combination of their time
derivatives.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (t : ℝ)

theorem frontTilt_smooth : ContDiff ℝ 1 (frontTilt P) :=
  P.plus.regular.add P.minus.regular

theorem frontVelocity_smooth : ContDiff ℝ 1 (frontVelocity D P) :=
  contDiff_const.mul (P.minus.regular.sub P.plus.regular)

theorem incident_continuous : Continuous (incident D P) :=
  continuous_const.mul (((P.minus.regular.continuous_deriv le_rfl).div_const _).sub
    ((P.plus.regular.continuous_deriv le_rfl).div_const _))

theorem tilt_rate : deriv (frontTilt P) t = deriv P.plus.value t + deriv P.minus.value t :=
  ((P.plus.regular.differentiable le_rfl t).hasDerivAt.add
    (P.minus.regular.differentiable le_rfl t).hasDerivAt).deriv

theorem velocity_rate : deriv (frontVelocity D P) t =
    D.c*(deriv P.minus.value t - deriv P.plus.value t) :=
  (((P.minus.regular.differentiable le_rfl t).hasDerivAt.sub
    (P.plus.regular.differentiable le_rfl t).hasDerivAt).const_mul _).deriv

theorem trace_ode :
    (D.m^2-D.k)*incident D P t =
      D.k*deriv (frontTilt P) t + D.m*deriv (frontVelocity D P) t := by
  rw [tilt_rate,velocity_rate,incident,← gap]
  have hs := (slow_pos D).ne'
  have hf := (fast_pos D).ne'
  field_simp
  unfold slow fast Regime.k
  ring

def compose (K V : Signal) : Waves where
  plus := ⟨fun s => (K.value s-V.value s/D.c)/2,
    (K.regular.sub (V.regular.div_const _)).div_const _⟩
  minus := ⟨fun s => (K.value s+V.value s/D.c)/2,
    (K.regular.add (V.regular.div_const _)).div_const _⟩

theorem compose_tilt (K V : Signal) : frontTilt (compose D K V) = K.value := by
  funext s
  simp only [compose,frontTilt]
  ring

theorem compose_velocity (K V : Signal) : frontVelocity D (compose D K V) = V.value := by
  funext s
  simp only [compose,frontVelocity]
  have h := D.c_pos.ne'
  field_simp
  ring

theorem signals_equal {f g : Signal} (he : f.value = g.value) : f = g := by
  cases f
  cases g
  cases he
  rfl

theorem traces_injective {Q : Waves} (hk : frontTilt P = frontTilt Q)
    (hv : frontVelocity D P = frontVelocity D Q) : P = Q := by
  have he (u : ℝ) : P.plus.value u = Q.plus.value u ∧ P.minus.value u = Q.minus.value u := by
    have hv' := mul_left_cancel₀ D.c_pos.ne' (show D.c*(P.minus.value u - P.plus.value u) =
      D.c*(Q.minus.value u - Q.plus.value u) from congrFun hv u)
    have hk' := congrFun hk u
    unfold frontTilt at hk'
    constructor <;> linarith only [hv',hk']
  have hp := signals_equal (f:=P.plus) (g:=Q.plus) (funext fun u => (he u).1)
  have hm := signals_equal (f:=P.minus) (g:=Q.minus) (funext fun u => (he u).2)
  cases P
  cases Q
  cases hp
  cases hm
  rfl

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.frontTilt_smooth
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.frontVelocity_smooth
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.incident_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.tilt_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.velocity_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.trace_ode
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.compose_tilt
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.compose_velocity
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.signals_equal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.traces_injective
