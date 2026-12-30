import ImpactDiffuseFrontShearBox
import ImpactDiffuseFrontShearPopulation
import ImpactDiffuseFrontShearPotentialBalance

/-!
An exact integrated potential-vorticity production law. The signed total in a space-time box
factors into the change of transverse velocity, the variation of the specific entropy jump and
the depth. Oscillatory waves can therefore have zero net production despite nonzero local
source.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

variable (D : Regime) (P : Waves)

def entropyRise (y : ℝ) := ent D true y - ent D false y

theorem rise_smooth : ContDiff ℝ 1 (entropyRise D) :=
  (ent_smooth D true).sub (ent_smooth D false)

theorem rise_rate (y : ℝ) :
    deriv (entropyRise D) y = entropySlope D true y - entropySlope D false y :=
  (((ent_smooth D true).differentiable le_rfl y).hasDerivAt.sub
    ((ent_smooth D false).differentiable le_rfl y).hasDerivAt).deriv

theorem increasing_rise : StrictMono (entropyRise D) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [rise_rate]
  exact entropySlope_jump D y

theorem rate_integral (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) {a b : ℝ} (h : a ≤ b) :
    (∫ x in Icc a b, deriv f x) = f b - f a := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable le_rfl x)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)

variable (t₀ t₁ a b d e : ℝ)

theorem box_source (ht : t₀ ≤ t₁) (ha : a ≤ b) (hd : d ≤ e) :
    (∫ y in box t₀ t₁ a b d e, potentialSource D P y) =
      (frontVelocity D P t₁ - frontVelocity D P t₀) *
        ((entropyRise D b - entropyRise D a) * (e-d)) := by
  have he : potentialSource D P = fun y =>
      deriv (frontVelocity D P) (y 0) * (deriv (entropyRise D) (y 1) * (fun _ : ℝ => 1) (y 2)) := by
    funext y
    rw [potentialSource,sourceWeight,rise_rate,mul_one,mul_comm]
  rw [he,box_product t₀ t₁ a b d e (deriv (frontVelocity D P)) (deriv (entropyRise D))
    (fun _ => 1),rate_integral _ (frontVelocity_smooth D P) ht,
    rate_integral _ (rise_smooth D) ha,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hd)]

theorem box_zero_iff (ht : t₀ ≤ t₁) (ha : a < b) (hd : d < e) :
    (∫ y in box t₀ t₁ a b d e, potentialSource D P y) = 0 ↔
      frontVelocity D P t₁ = frontVelocity D P t₀ := by
  rw [box_source D P _ _ _ _ _ _ ht ha.le hd.le,mul_eq_zero,
    or_iff_left (mul_pos (sub_pos.mpr (increasing_rise D ha)) (sub_pos.mpr hd)).ne',sub_eq_zero]

theorem sensor_source (ha : a ≤ b) :
    area (Curved.shock D.speed) (potentialSource D P) (sensor D P a b).φ =
      (frontVelocity D P 1 - frontVelocity D P 0) * (entropyRise D b - entropyRise D a) := by
  have he (y : Vec) : potentialSource D P y * (sensor D P a b).φ (face (Curved.shock D.speed) y) =
      (box 0 1 a b 0 1).indicator (potentialSource D P) y := by
    change potentialSource D P y * (DiffuseFront.sensor D a b).φ _ =
      (band a b).indicator _ y
    rw [window_trace]
    by_cases h : y ∈ band a b <;> simp [h]
  simp only [area,he,integral_indicator
    (show MeasurableSet (box 0 1 a b 0 1) from measurableSet_Icc),
    box_source D P _ _ _ _ _ _ zero_le_one ha zero_le_one,sub_zero,mul_one]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.rise_smooth
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.rise_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.increasing_rise
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.rate_integral
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.box_source
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.box_zero_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.sensor_source
