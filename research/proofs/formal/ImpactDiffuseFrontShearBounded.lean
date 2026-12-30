import ImpactDiffuseFrontShearPacket

/-!
Superpose identical incident signals of opposite shear families. The tangential velocity on
the shock is then zero at every time, but its normal derivative is nonzero at every finite
time for any nonzero requested peak.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (b Ω ε t : ℝ) (j : Bool) (x : X)

def balanced : Waves := ⟨pulse D b Ω ε,pulse D b Ω ε⟩

theorem balanced_rest :
    frontVelocity D (balanced D b Ω ε) = 0 := by
  funext u
  simp [balanced,frontVelocity]

theorem balanced_curl (he : 0 < ε) :
    incident D (balanced D b Ω ε) t = Ω * weight (argument D b Ω ε t) := by
  apply mul_left_cancel₀ (sub_pos.mpr D.shear).ne'
  rw [trace_ode,tilt_rate,balanced_rest]
  simp only [balanced,pulse_rate D b Ω ε t he,deriv_zero,mul_zero,add_zero,gain]
  have hk := D.k_pos.ne'
  field_simp
  ring

theorem balanced_peak (he : 0 < ε) : incident D (balanced D b Ω ε) b = Ω := by
  rw [balanced_curl D b Ω ε b he]
  simp [argument,peak]

theorem always_rotating (he : 0 < ε) (ho : Ω ≠ 0) :
    incident D (balanced D b Ω ε) t ≠ 0 := by
  rw [balanced_curl D b Ω ε t he]
  exact mul_ne_zero ho (window _).1.ne'

theorem unique_peak (he : 0 < ε) (ho : Ω ≠ 0) (ht : t ≠ b) :
    |incident D (balanced D b Ω ε) t| < |Ω| := by
  rw [balanced_curl D b Ω ε t he,abs_mul,abs_of_pos (window _).1]
  apply mul_lt_of_lt_one_right (abs_pos.mpr ho)
  apply strict_window
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero
    (div_ne_zero (mul_ne_zero (sub_pos.mpr D.shear).ne' ho) D.k_pos.ne')) he.ne')
    (sub_ne_zero.mpr ht)

theorem globally_small (he : 0 < ε) :
    |(body D (balanced D b Ω ε) j).F x 2 0| < ε ∧
    |(body D (balanced D b Ω ε) j).v x 2| < D.c*ε := by
  have hp : |signal D j (fast D) (pulse D b Ω ε) x| < ε/2 := pulse_bound D b Ω ε _ he
  have hm : |signal D j (slow D) (pulse D b Ω ε) x| < ε/2 := pulse_bound D b Ω ε _ he
  change |tilt D (balanced D b Ω ε) j x| < ε ∧ |velocityZ D (balanced D b Ω ε) j x| < D.c*ε
  simp only [tilt,velocityZ,balanced]
  constructor
  · exact (abs_add_le _ _).trans_lt ((add_lt_add hp hm).trans_eq (add_halves _))
  rw [abs_mul,abs_of_pos D.c_pos]
  exact mul_lt_mul_of_pos_left ((abs_sub _ _).trans_lt
    ((add_lt_add hm hp).trans_eq (add_halves _))) D.c_pos

theorem lab_face (hx : OnPlane D x) :
    laboratory D (balanced D b Ω ε) x = DiffuseFront.laboratory D := by
  apply lab_normal
  exact (trace_values D _ false x hx).2.trans (congrFun (balanced_rest D b Ω ε) _)

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.balanced_rest
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.balanced_curl
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.balanced_peak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.always_rotating
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.unique_peak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.globally_small
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.lab_face
