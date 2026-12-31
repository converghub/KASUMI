import ImpactDiffuseFrontShearThroughput

/-!
The thermodynamic gradient is computed from the actual transverse stratification. Both
branches have the same temperature derivative and different negative entropy derivatives. The
ratio of the latter lies strictly between one fifth and one third.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (j : Bool) (y : ℝ)

open Real

def thermalSlope := D.scale*(-exp y/(32+exp y)^2)
def entropySlope := deriv (ent D j) y
def decay := temp D false y / temp D true y

theorem thermal_derivative : HasDerivAt (temp D j) (thermalSlope D y) y := by
  have h := ((Real.hasDerivAt_exp y).const_add 32).inv (by positivity)
  apply ((((h.const_add (1/32)).add_const (if j then 1/8 else 0))).const_mul D.scale).congr_deriv
  simp [thermalSlope]

theorem thermal_negative : thermalSlope D y < 0 :=
  mul_neg_of_pos_of_neg D.scale_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos y)) (by positivity))

theorem entropy_formula : entropySlope D j y = thermalSlope D y / temp D j y :=
  ((thermal_derivative D j y).log (temp_pos D j y).ne').deriv

theorem entropySlope_continuous : Continuous (entropySlope D j) :=
  (ent_smooth D j).continuous_deriv le_rfl

theorem entropySlope_negative : entropySlope D j y < 0 := by
  rw [entropy_formula]
  exact div_neg_of_neg_of_pos (thermal_negative D y) (temp_pos D j y)

theorem entropy_ratio :
    entropySlope D true y = decay D y * entropySlope D false y := by
  rw [entropy_formula,entropy_formula,decay]
  have h := (temp_pos D false y).ne'
  have g := (temp_pos D true y).ne'
  field_simp
  ring

theorem decay_band : 1/5 < decay D y ∧ decay D y < 1/3 := by
  rw [decay,lt_div_iff₀ (temp_pos D true y),div_lt_iff₀ (temp_pos D true y)]
  obtain ⟨hl,hu⟩ := bounds y
  simp only [temp,Bool.false_eq_true,if_false,if_true,add_zero]
  constructor <;> nlinarith only [mul_pos D.scale_pos (sub_pos.mpr hl),
    mul_pos D.scale_pos (sub_pos.mpr hu)]

theorem entropySlope_jump : 0 < entropySlope D true y - entropySlope D false y := by
  rw [entropy_ratio]
  have he : decay D y < 1 := (decay_band D y).2.trans (by norm_num)
  nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr he) (entropySlope_negative D false y)]

def entropyScalar (x : X) := ent D j (x 2)

theorem entropy_dx (x : X) (k : Slot) :
    dx k (entropyScalar D j) x = entropySlope D j (x 2)*basis k 2 := by
  have h : ContDiff ℝ 1 (entropyScalar D j) :=
    (ent_smooth D j).comp (contDiff_apply ℝ ℝ (2:Slot))
  have hd := ((ent_smooth D j).differentiable le_rfl _).hasDerivAt.comp 0
    (Curved.ray_deriv x k 2)
  rw [(along (h.differentiable le_rfl x) k).unique hd,ray_zero]
  rfl

theorem gain_derivative (t z : ℝ) :
    HasDerivAt (fun u => entropyGain D ![t,u,z])
      (D.m*(entropySlope D true y-entropySlope D false y)) y := by
  have h (i : Bool) := ((ent_smooth D i).differentiable le_rfl y).hasDerivAt.const_mul D.m
  exact ((h true).sub (h false)).congr_deriv (mul_sub _ _ _).symm

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.thermal_derivative
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.thermal_negative
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropy_formula
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropySlope_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropySlope_negative
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropy_ratio
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.decay_band
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropySlope_jump
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.entropy_dx
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.gain_derivative
