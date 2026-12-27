import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import GrainExchangeOrbit

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! The normalized volume model is given by an explicit spherical chart.
The radial density is 3r², the absolute polar cosine is uniform, and
azimuth is uniform on each of the four paired quadrants. The linear
transformation to the spheroid is applied to all three Cartesian columns
inside the integrand. The proof evaluates these integrals, without taking
any volume moment as input. -/

open MeasureTheory intervalIntegral

theorem polar_polynomial (a b : ℝ) :
    (∫ t in (0:ℝ)..1, a + t^2*b) = a + b/3 := by
  let P := fun t : ℝ => a*t + t^3*(b/3)
  have h (t : ℝ) : HasDerivAt P (a + t^2*b) t := by
    unfold P
    convert ((hasDerivAt_id' t).const_mul a).add (((hasDerivAt_id' t).pow 3).mul_const (b/3))
      using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold P
  ring

theorem radial_polynomial (a b : ℝ) :
    (∫ r in (0:ℝ)..1, 3*r^2*(a + r^2*b/3)) = a + b/5 := by
  let P := fun r : ℝ => r^3*a + r^5*(b/5)
  have h (r : ℝ) : HasDerivAt P (3*r^2*(a + r^2*b/3)) r := by
    unfold P
    convert (((hasDerivAt_id' r).pow 3).mul_const a).add
      (((hasDerivAt_id' r).pow 5).mul_const (b/5)) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold P
  ring

def sectionRadius (r t : ℝ) := r * Real.sqrt (1-t^2)
def azimuth (g : Grain) (f : V → ℝ) (r t : ℝ) :=
  (2/Real.pi) * ∫ φ in (0:ℝ)..Real.pi/2,
    quadrants f (column g 0) (column g 1) (column g 2)
      (sectionRadius r t * Real.cos φ) (sectionRadius r t * Real.sin φ) (r*t)
def spherical (g : Grain) (f : V → ℝ) (r : ℝ) :=
  ∫ t in (0:ℝ)..1, azimuth g f r t
def uniformVolume (g : Grain) (f : V → ℝ) :=
  g.M * ∫ r in (0:ℝ)..1, 3*r^2*spherical g f r

theorem radius_sq (r t φ : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    (sectionRadius r t * Real.cos φ)^2 + (sectionRadius r t * Real.sin φ)^2 =
      r^2*(1-t^2) := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have h : 0 ≤ 1-t^2 := by nlinarith only [ht.1,ht.2]
  rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,sectionRadius,
    mul_pow,Real.sq_sqrt h]

variable (g : Grain) (f : V → ℝ) (c : ℝ) (Q : Bilinear3)

def lateral (g : Grain) (Q : Bilinear3) :=
  (Q (column g 0) (column g 0) + Q (column g 1) (column g 1))/2

theorem azimuth_eval (h : EvenPart f c Q) (r t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    azimuth g f r t =
      (c + r^2*lateral g Q) + t^2*(r^2*(Q (column g 2) (column g 2) - lateral g Q)) := by
  simp only [azimuth,even_quadrants _ _ _ h,radius_sq r t _ ht,intervalIntegral.integral_const,
    smul_eq_mul,lateral]
  have hp := Real.pi_pos
  field_simp
  ring

theorem spherical_eval (h : EvenPart f c Q) (r : ℝ) :
    spherical g f r = c + r^2 * momentTrace g Q / 3 := by
  have hh := intervalIntegral.integral_congr (μ:=volume)
    (a:=(0:ℝ)) (b:=1) (f:=azimuth g f r)
    (g:=fun t => (c + r^2*lateral g Q) + t^2*(r^2*(Q (column g 2) (column g 2) - lateral g Q)))
    (fun t ht => azimuth_eval g f c Q h r t ht)
  rw [spherical,hh,polar_polynomial,momentTrace,lateral]
  ring

theorem uniform_eval (h : EvenPart f c Q) :
    uniformVolume g f = g.M * (c + momentTrace g Q / 5) := by
  simp only [uniformVolume,spherical_eval _ _ _ _ h,radial_polynomial]

theorem six_integral (h : EvenPart f c Q) :
    (∑ q, massNode g * f (arm g q)) = uniformVolume g f := by
  rw [support_quadratic _ _ _ _ h,uniform_eval _ _ _ _ h]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.polar_polynomial
#print axioms Kasumi.GrainExchange.radial_polynomial
#print axioms Kasumi.GrainExchange.radius_sq
#print axioms Kasumi.GrainExchange.azimuth_eval
#print axioms Kasumi.GrainExchange.spherical_eval
#print axioms Kasumi.GrainExchange.uniform_eval
#print axioms Kasumi.GrainExchange.six_integral
