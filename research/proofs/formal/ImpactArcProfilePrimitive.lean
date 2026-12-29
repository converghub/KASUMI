import ImpactArcProfileSquare
import ImpactArcProfileVortex

/-! The direct and reciprocal primitives used by the energy and entropy fluxes.
Every real endpoint, including a reversed interval, uses the same formulas. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (x : ℝ)

def correction :=
  Real.log (num p x) + 2*p.s/scale p * Real.arctan (zeta p x)

def primitive := x - factor p * Real.log (den p x)
def reciprocal := x + factor p * correction p x

theorem correction_derivative :
    HasDerivAt (correction p) (2*K p^2*x / num p x) x := by
  have h := (num_derivative p x).log (num_pos p x).ne'
  refine (h.add ((arctan_derivative p x).const_mul (2*p.s/scale p))).congr_deriv ?_
  have hh := scale_pos p
  have hn := num_pos p x
  field_simp
  ring

theorem direct : HasDerivAt (primitive p) (branch p x) x := by
  have h := (den_derivative p x).log (den_pos p x).ne'
  refine ((hasDerivAt_id' x).sub (h.const_mul (factor p))).congr_deriv ?_
  have hk := K_pos p
  rw [factor,branch]
  have hd := den_pos p x
  field_simp
  ring

theorem inverse : HasDerivAt (reciprocal p) (branch p x)⁻¹ x := by
  refine ((hasDerivAt_id' x).add ((correction_derivative p x).const_mul (factor p))).congr_deriv ?_
  rw [factor,ratio,inv_div]
  have hn := num_pos p x
  have hk := K_pos p
  field_simp
  rw [num]
  ring

theorem integrate (a b : ℝ) :
    (∫ y in a..b, sound p y) = primitive p (b+1/2) - primitive p (a+1/2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => primitive p (y+1/2)) _ ((smooth p).continuous.intervalIntegrable _ _)
  intro y _
  simpa [Function.comp_def,sound] using
    (direct p (y+1/2)).comp y ((hasDerivAt_id' y).add_const (1/2))

theorem integrate_inverse (a b : ℝ) :
    (∫ y in a..b, (sound p y)⁻¹) = reciprocal p (b+1/2) - reciprocal p (a+1/2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => reciprocal p (y+1/2)) _
    (((smooth p).continuous.inv₀ (fun y => (sound_pos p y).ne')).intervalIntegrable _ _)
  intro y _
  simpa [Function.comp_def,sound] using
    (inverse p (y+1/2)).comp y ((hasDerivAt_id' y).add_const (1/2))

theorem no_curl (h : p.s = 0) :
    sound p x = 1 ∧ primitive p x = x ∧ reciprocal p x = x := by
  simp [primitive,reciprocal,factor,sound,branch,h]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.correction_derivative
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.direct
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.inverse
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.integrate
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.integrate_inverse
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.no_curl
