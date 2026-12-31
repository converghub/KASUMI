import ImpactDiffuseFrontShearStratification

/-!
One-sided entropy potential vorticity q = curl(v)·grad(s)/ρ. Its magnitude decreases
through this thermally stratified shock. The product θq is transmitted
exactly. Only classical one-sided gradients are multiplied.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def entropyGradient : Vec := fun i => dx i.succ (entropyScalar D j) x

def pv := Interface.volume (body D P j) x * dot (curl (body D P j) x) (entropyGradient D j x)

theorem pv_formula :
    pv D P j x = Interface.volume (body D P j) x * curl (body D P j) x 1 *
      entropySlope D j (x 2) := by
  simp +decide [pv,dot,entropyGradient,entropy_dx,Fin.sum_univ_three,basis,
    Pi.single_apply,mul_assoc]

theorem pv_trace (hx : OnPlane D x) :
    pv D P j x = incident D P (x 0)*entropySlope D j (x 2) := by
  rw [pv_formula,specific_curl D P j x hx]

theorem pv_ratio (hx : OnPlane D x) :
    pv D P true x = decay D (x 2)*pv D P false x := by
  rw [pv_trace D P _ _ hx,pv_trace D P _ _ hx,entropy_ratio]
  ring

theorem pv_nonzero (hx : OnPlane D x) (ho : incident D P (x 0) ≠ 0) :
    pv D P j x ≠ 0 := by
  rw [pv_trace D P _ _ hx]
  exact mul_ne_zero ho (entropySlope_negative D j _).ne

theorem pv_attenuation (hx : OnPlane D x) (ho : incident D P (x 0) ≠ 0) :
    |pv D P false x| / 5 < |pv D P true x| ∧
    |pv D P true x| < |pv D P false x| / 3 := by
  obtain ⟨h₁,h₂⟩ := decay_band D (x 2)
  have hp : 0 < decay D (x 2) := lt_trans (by norm_num) h₁
  have hu := abs_pos.mpr (pv_nonzero D P false x hx ho)
  rw [pv_ratio D P x hx,abs_mul,abs_of_pos hp]
  constructor <;> linarith only [mul_lt_mul_of_pos_right h₁ hu,mul_lt_mul_of_pos_right h₂ hu]

theorem temperature_gradient :
    (body D P j).θ x * entropySlope D j (x 2) = D.B * thermalSlope D (x 2) := by
  change D.B * temp D j (x 2) * _ = _
  rw [entropy_formula,mul_assoc,mul_div_cancel₀ _ (temp_pos D j _).ne']

theorem weighted_transmission (hx : OnPlane D x) :
    (body D P true).θ x * pv D P true x = (body D P false).θ x * pv D P false x := by
  rw [pv_trace D P _ _ hx,pv_trace D P _ _ hx,mul_left_comm,mul_left_comm
    ((body D P false).θ x),temperature_gradient,temperature_gradient]

theorem warming_value :
    (body D P true).θ x - (body D P false).θ x = D.gain := by
  simp [body,DiffuseFront.body,temp]
  linarith only [D.scaled]

def pvEstimate :=
  D.m * ((body D P false).θ x * (pv D P false x / pv D P true x - 1))

theorem baseline_estimate (hx : OnPlane D x) (ho : incident D P (x 0) ≠ 0) :
    pvEstimate D P x = D.heating := by
  have ht := weighted_transmission D P x hx
  rw [pvEstimate,mul_sub,mul_one,←mul_div_assoc,←ht,
    mul_div_cancel_right₀ _ (pv_nonzero D P true x hx ho),warming_value]
  rfl

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pv_formula
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pv_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pv_ratio
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pv_nonzero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pv_attenuation
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.temperature_gradient
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.weighted_transmission
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.warming_value
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.baseline_estimate
