import ImpactDiffuseFrontShearThroughput
import ImpactDiffuseFrontShearEnergyCurrent
import ImpactDiffuseFrontShearBounds

/-!
A nonzero through-flux example. A single varying slow mode rides on a constant shear of both
families. The offset ensures strictly positive transmitted mechanical power even at the
instant where the transverse velocity vanishes.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (b Ω ε t : ℝ) (j : Bool) (x : X)

def scale := 2*D.c*Ω/fast D

def passing : Waves where
  plus := ⟨fun _ => ε/4,contDiff_const⟩
  minus := ⟨fun u => ε/4 + (pulse D b (scale D Ω) ε).value u,
    contDiff_const.add (pulse D b (scale D Ω) ε).regular⟩

theorem speed_scale : gain D (scale D Ω) = 2*slow D*Ω/D.c := by
  rw [gain,scale,←gap,Regime.k]
  have h := (fast_pos D).ne'
  have hc := D.c_pos.ne'
  field_simp
  ring

theorem pulse_gradient (he : 0 < ε) :
    deriv (passing D b Ω ε).minus.value t =
      slow D*Ω/D.c * weight (argument D b (scale D Ω) ε t) := by
  have h := (((pulse D b (scale D Ω) ε).regular.differentiable le_rfl t).hasDerivAt.const_add
    (ε/4)).deriv
  refine h.trans ?_
  rw [pulse_rate D _ _ ε _ he,speed_scale]
  ring

theorem curl_input (he : 0 < ε) :
    incident D (passing D b Ω ε) t = Ω * weight (argument D b (scale D Ω) ε t) := by
  have hz : deriv (passing D b Ω ε).plus.value t = 0 := (hasDerivAt_const _ _).deriv
  rw [incident,pulse_gradient D _ _ ε _ he,hz,zero_div,sub_zero]
  have hc := D.c_pos.ne'
  have hs := (slow_pos D).ne'
  field_simp
  ring

theorem passage_input (hx : OnPlane D x) :
    throughput D (passing D b Ω ε) j x = slow D * incident D (passing D b Ω ε) (x 0) := by
  have hz : deriv (passing D b Ω ε).plus.value (x 0) = 0 := (hasDerivAt_const _ _).deriv
  rw [flux_pair D _ j _ hx,fastCurl,slowCurl,incident,hz]
  ring

theorem through_nonzero (he : 0 < ε) (ho : Ω ≠ 0) (hx : OnPlane D x) :
    throughput D (passing D b Ω ε) j x ≠ 0 := by
  rw [passage_input D _ _ _ _ _ hx,curl_input D _ _ _ _ he]
  exact mul_ne_zero (slow_pos D).ne' (mul_ne_zero ho (window _).1.ne')

theorem full_pulse (he : 0 < ε) :
    curl (body D (passing D b Ω ε) j) x 1 =
      (stretchX D j)⁻¹ * (Ω * weight (argument D b (scale D Ω) ε (phase D j (slow D) x))) := by
  rw [profile,←curl_input D b Ω ε _ he,incident]
  have hz (u : ℝ) : deriv (passing D b Ω ε).plus.value u = 0 := (hasDerivAt_const _ _).deriv
  rw [hz,hz]

theorem everywhere_rotating (he : 0 < ε) (ho : Ω ≠ 0) :
    curl (body D (passing D b Ω ε) j) x 1 ≠ 0 := by
  rw [full_pulse D _ _ _ _ _ he]
  exact mul_ne_zero (inv_pos.mpr (stretch_pos D j)).ne' (mul_ne_zero ho (window _).1.ne')

theorem positive_excess (he : 0 < ε) (hx : OnPlane D x) :
    0 < increment D (passing D b Ω ε) j x D.speed := by
  rw [power_trace D _ _ _ hx]
  exact positive_power D _ _ (.inl (div_pos he (by norm_num : (0:ℝ)<4)).ne')

theorem at_center (he : 0 < ε) (hx : OnPlane D x) (hb : x 0 = b) :
    curl (body D (passing D b Ω ε) false) x 1 = Ω ∧
    curl (body D (passing D b Ω ε) true) x 1 = D.r*Ω ∧
    throughput D (passing D b Ω ε) j x = slow D*Ω ∧
    laboratory D (passing D b Ω ε) x = DiffuseFront.laboratory D := by
  have hz : incident D (passing D b Ω ε) (x 0) = Ω := by
    rw [curl_input D b Ω ε _ he,hb]
    simp [argument,peak]
  rw [upstream D _ _ hx,downstream D _ _ hx,passage_input D _ _ _ _ _ hx,hz]
  refine ⟨rfl,rfl,rfl,lab_normal D _ x ?_⟩
  change velocityZ D _ false x = _
  rw [(trace_values D _ false x hx).2,hb]
  simp [frontVelocity,passing,pulse_center]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.speed_scale
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pulse_gradient
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.curl_input
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.passage_input
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.through_nonzero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.full_pulse
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.everywhere_rotating
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.positive_excess
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.at_center
