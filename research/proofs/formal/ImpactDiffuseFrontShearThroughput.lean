import ImpactDiffuseFrontShearCirculation
import ImpactDiffuseFrontShearBounded

/-!
Separate the one-sided curl from the signed vorticity flux. Normal passage equals the time
derivative of the common transverse velocity. In particular the balanced construction can have
large nonzero curl and zero net signed flux because the elastic contribution cancels
advection.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def throughput := Wedge.work (level (Curved.shock D.speed)) (vortex (body D P j)) x

theorem flux_pair (hx : OnPlane D x) :
    throughput D P j x = fast D*fastCurl D P (x 0) + slow D*slowCurl D P (x 0) := by
  have h : throughput D P j x =
      Wedge.work (level (Curved.shock D.speed)) (carrier D (fast D) (fastCurl D P) j) x +
      Wedge.work (level (Curved.shock D.speed)) (carrier D (slow D) (slowCurl D P) j) x := by
    simp only [throughput,Wedge.work,decomposition,add_mul,Finset.sum_add_distrib]
  rw [h,through,through,phase_trace D j _ x hx,phase_trace D j _ x hx]

theorem passage_law (hx : OnPlane D x) :
    throughput D P j x = deriv (frontVelocity D P) (x 0) := by
  rw [flux_pair D P j x hx,velocity_rate,fastCurl,slowCurl]
  have hf := (fast_pos D).ne'
  have hs := (slow_pos D).ne'
  field_simp
  ring

theorem advection (hx : OnPlane D x) :
    ((body D P j).v x 0 - D.speed) * curl (body D P j) x 1 = D.m*incident D P (x 0) := by
  have h : (body D P j).v x 0 - D.speed = D.m*stretchX D j := trace_relative D j
  rw [h,mul_assoc,←volume_eq D P j x,specific_curl D P j x hx]

theorem stress_flux (hx : OnPlane D x) :
    Interface.volume (body D P j) x * dx 1 (traction (body D P j) 2 1) x =
      deriv (frontVelocity D P) (x 0) - D.m * incident D P (x 0) := by
  rw [←passage_law D P j x hx,←advection D P j x hx]
  simp +decide [throughput,Wedge.work,vortex,Curved.shock_dx,Fin.sum_univ_four,
    basis,Pi.single_apply]
  ring

theorem balanced_cancel (b Ω ε : ℝ) (hx : OnPlane D x) :
    throughput D (balanced D b Ω ε) j x = 0 ∧
    Interface.volume (body D (balanced D b Ω ε) j) x *
      dx 1 (traction (body D (balanced D b Ω ε) j) 2 1) x =
        -(D.m * incident D (balanced D b Ω ε) (x 0)) := by
  rw [passage_law D _ _ _ hx,stress_flux D _ _ _ hx,balanced_rest]
  simp

theorem strict_transmission (hx : OnPlane D x) (h : P.plus = rest) :
    throughput D P j x = slow D * incident D P (x 0) := by
  simp [flux_pair D P j x hx,incident,fastCurl,slowCurl,h,rest]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.flux_pair
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.passage_law
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.advection
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.stress_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.balanced_cancel
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.strict_transmission
